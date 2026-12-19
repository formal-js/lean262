module

public import Ecma262.Grammar.TokenAudit.FastIdentifier.Private
public import Ecma262.Grammar.TokenAudit.FastIdentifier.Span
public import Ecma262.Grammar.Chart.Lexer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! §12.7 IdentifierName and PrivateIdentifier. This fast path classifies
raw names only. Keywords and contextual spellings remain IdentifierName
at lexical level. A possible Unicode escape delegates to the normal lexer. -/

namespace Ecma262.Grammar.TokenAudit
open RawName

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}

private def plain (c : Config) (g : Goal) (p : CodePoint) (tail : Source) :
    Option (Chart.Lexeme c g (p::tail)) :=
  if yes : allowed true p then
    have start := (allowed_eq true p).symm.trans yes
    (scan tail).map fun s =>
      .found (p::s.chunk) s.rest (by rw (occs := .pos [1]) [s.parts]; exact longest start s.clean s.stop)
        (.isFalse (keep start))
  else none

private def privateName (c : Config) (g : Goal) (tag : CodePoint) (hash : tag = 35) :
    (src : Source) → Option (Chart.Lexeme c g (tag::src))
  | [] => none
  | p::tail =>
    if yes : allowed true p then
      have start := (allowed_eq true p).symm.trans yes
      (scan tail).map fun s =>
        .found (tag::p::s.chunk) s.rest
          (by rw [hash]; rw (occs := .pos [1]) [s.parts]; exact privateLongest start s.clean s.stop)
          (.isFalse (by rw [hash]; exact privateKeep start))
    else none

/-- An optional certified longest lexeme under the requested goal. A miss
carries no rejection claim, in particular for hashbangs and escapes. -/
def identifierFast (c : Config) (g : Goal) : (src : Source) → Option (Chart.Lexeme c g src)
  | [] => none
  | p::tail =>
    if h : p = 35 then privateName c g p h tail else plain c g p tail

/-- Every unescaped name ending at a definite boundary takes the fast path.
The remaining source is unconstrained beyond that boundary. -/
theorem identifierFast_plain (c : Config) (g : Goal) (start : identifierCharAllowed true p)
    (ok : Clean chunk) (stop : Boundary rest) :
    (identifierFast c g (p::(chunk ++ rest))).bind Chart.Lexeme.split? =
      some (p::chunk,rest) := by
  have nh : p ≠ 35 := by rintro rfl; contradiction
  obtain ⟨s,eq,chunkEq,restEq⟩ := scan_complete ok stop
  rw [identifierFast,dite_eq_right nh,plain,dite_eq_left ((allowed_eq true p).trans start),eq]
  change some (p::s.chunk,s.rest) = _
  rw [chunkEq,restEq]

theorem identifierFast_private (c : Config) (g : Goal) (start : identifierCharAllowed true p)
    (ok : Clean chunk) (stop : Boundary rest) :
    (identifierFast c g (35::p::(chunk ++ rest))).bind Chart.Lexeme.split? =
      some (35::p::chunk,rest) := by
  obtain ⟨s,eq,chunkEq,restEq⟩ := scan_complete ok stop
  rw [identifierFast,dite_eq_left rfl,privateName,
    dite_eq_left ((allowed_eq true p).trans start),eq]
  change some (35::p::s.chunk,s.rest) = _
  rw [chunkEq,restEq]

/-- A successful call is always a retained token. In particular neither a
negative lexeme certificate nor a skip instruction can be returned here. -/
theorem identifierFast_found {hit : Chart.Lexeme c g src}
    (eq : identifierFast c g src = some hit) :
    ∃ chunk rest step keep, hit = .found chunk rest step (.isFalse keep) := by
  cases src with
  | nil => contradiction
  | cons x xs =>
    rw [identifierFast] at eq
    split at eq
    · cases xs with
      | nil => contradiction
      | cons y ys =>
        rw [privateName] at eq
        split at eq
        · cases h : scan ys with
          | none => rw [h] at eq; contradiction
          | some s =>
            rw [h,Option.map_some] at eq
            exact ⟨_,_,_,_,(Option.some.inj eq).symm⟩
        · contradiction
    · rw [plain] at eq
      split at eq
      · cases h : scan xs with
        | none => rw [h] at eq; contradiction
        | some s =>
          rw [h,Option.map_some] at eq
          exact ⟨_,_,_,_,(Option.some.inj eq).symm⟩
      · contradiction

/-- Reserved-word spelling, private supplementary name, join controls,
an unpaired surrogate as the next code point, escapes and initial hashbang. -/
theorem identifierFast_examples (c : Config) (g : Goal) :
    (identifierFast c g [114,101,116,117,114,110,32,120]).bind Chart.Lexeme.split? =
      some ([114,101,116,117,114,110],[32,120]) ∧
    (identifierFast c g [35,0x10400,0x200C,0x200D,0x301,48,125]).bind Chart.Lexeme.split? =
      some ([35,0x10400,0x200C,0x200D,0x301,48],[125]) ∧
    (identifierFast c g [36,95,0xD800]).bind Chart.Lexeme.split? = some ([36,95],[0xD800]) ∧
    identifierFast c g [95,92,117,48,48,54,49] = none ∧
    identifierFast c g [92,117,48,48,54,49] = none ∧
    identifierFast c .initial [35,33,95] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Grammar.TokenAudit
