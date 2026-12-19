module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Probe

@[expose] public section

/-! §12.7 IdentifierName and PrivateIdentifier. Success is equivalent
to there being a prefix in either lexical language, even when the decoded
escape value will later trigger a syntax error. -/

namespace Ecma262.Grammar.TokenAudit
open EscapedName

variable {c : Config} {g : Goal} {src chunk rest : Source}

/-- A single scanner for ordinary and escaped names. A failed probe
defers to the general lexer, leaving non-name terminals to other rules. -/
def fullIdentifierFast (c : Config) (g : Goal) (src : Source) :
    Option (Chart.Lexeme c g src) :=
  match eq : probe src with
  | none => none
  | some (n,r) =>
    have h := found eq c g
    some (.found (src.take n) r h.1 (.isFalse h.2.1))

theorem fullIdentifierFast_found {hit : Chart.Lexeme c g src}
    (eq : fullIdentifierFast c g src = some hit) :
    ∃ chunk rest step keep, hit = .found chunk rest step (.isFalse keep) ∧ IsName c src rest := by
  unfold fullIdentifierFast at eq
  split at eq <;> try contradiction
  rename_i _ _ read
  exact ⟨_,_,_,_,(Option.some.inj eq).symm,(found read c g).2.2⟩

theorem fullIdentifierFast_iff (c : Config) (g : Goal) (src : Source) :
    (fullIdentifierFast c g src).isSome = true ↔ ∃ rest, IsName c src rest := by
  constructor
  · intro h
    obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,r,_,_,_,name⟩ := fullIdentifierFast_found eq
    exact ⟨r,name⟩
  · rintro ⟨_,name⟩
    obtain ⟨⟨_,_⟩,eq⟩ := complete name
    unfold fullIdentifierFast
    split
    · rename_i miss; rw [miss] at eq; contradiction
    · rfl

/-- Exact correspondence at the chosen boundary, both directions. -/
theorem fullIdentifierFast_split :
    (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (chunk,rest) ↔
    Longest c g src chunk rest ∧ IsName c src rest := by
  constructor
  · intro ok
    obtain ⟨lex,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    have longest := (lex.split_iff chunk rest).mp eq
    obtain ⟨xs,ys,step,_,_,name⟩ := fullIdentifierFast_found hit
    exact ⟨longest,by rw [(longest.unique step).2]; exact name⟩
  · rintro ⟨step,name⟩
    obtain ⟨lex,hit⟩ := Option.isSome_iff_exists.mp ((fullIdentifierFast_iff c g src).mpr ⟨_,name⟩)
    exact Option.bind_eq_some_iff.mpr ⟨lex,hit,(lex.split_iff chunk rest).mpr step⟩

end Ecma262.Grammar.TokenAudit
