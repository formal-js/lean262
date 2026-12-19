module

public import Ecma262.Grammar.TokenAudit.Common
public import Ecma262.Grammar.TriviaAudit.Goals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq optional fixed singleton)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

def Quote (q : CodePoint) := q = 34 ∨ q = 39
def charNT (q : CodePoint) := if q = 34 then NT.DoubleStringCharacter else NT.SingleStringCharacter
def charsNT (q : CodePoint) := if q = 34 then NT.DoubleStringCharacters else NT.SingleStringCharacters

variable {c : Config} {g : Goal} {src tail rest : Source} {q p : CodePoint}

private def others := (TriviaAudit.nonHash.erase .StringLiteral) ++
  [.PrivateIdentifier,.HashbangComment]

private theorem closed (c : Config) (quote : Quote q) : ParseFailure.Closed c others q := by
  rcases quote with rfl|rfl <;> rcases c with ⟨_|_,_|_,_⟩ <;> rfl

theorem keep (quote : Quote q) : ¬trivia c (q::src) rest := by
  rintro (h|h|h|h|h) <;> exact ParseFailure.Closed.noLexical (closed c quote) (by decide) h

theorem only (quote : Quote q) :
    lexical c g.nt (q::src) rest ↔ lexical c .StringLiteral (q::src) rest := by
  rw [token_iff (keep quote)]
  constructor
  · rintro ⟨nt,m,h⟩
    have check : (common ++ extra g).all (fun k => k == .StringLiteral || others.contains k) := by
      cases g <;> rfl
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check _ m) with yes|no
    · cases beq_iff_eq.mp yes; exact h
    · exact False.elim (ParseFailure.Closed.noLexical (closed c quote) (List.contains_iff_mem.mp no) h)
  · exact fun h => ⟨_,List.mem_append.mpr (.inl (by decide)),h⟩

/-- The suffix directly after an opening quote consists of an optional
non-empty StringCharacters derivation followed by the matching quote. -/
def Body (c : Config) (q : CodePoint) (src rest : Source) :=
  Reads c [.opt (.call (charsNT q) [])] src (q::rest)

private theorem delimited (q : CodePoint) (nt : NT) :
    Reads c [.chars [q.val],.opt (.call nt []),.chars [q.val]] src rest ↔
      ∃ tail, src = q :: tail ∧ Reads c [.opt (.call nt [])] tail (q::rest) := by
  rw [seq]
  refine exists_congr fun _ => and_congr (fixed [q]) ?_
  rw [seq]
  constructor
  · rintro ⟨_,read,last⟩
    rw [(fixed [q]).mp last] at read
    exact read
  · exact fun read => ⟨_,read,(fixed [q]).mpr rfl⟩

theorem string_iff (quote : Quote q) :
    lexical c .StringLiteral (q::src) rest ↔ Body c q src rest := by
  have rows : productions c .StringLiteral = rulesStringLiteral := rfl
  rw [TriviaAudit.alternatives rows]
  have a := delimited (c := c) (src := q::src) (rest := rest) 34 .DoubleStringCharacters
  have b := delimited (c := c) (src := q::src) (rest := rest) 39 .SingleStringCharacters
  apply (or_congr a b).trans
  rcases quote with rfl|rfl <;>
    simp only [List.cons.injEq,exists_eq_left',true_and,Body,charsNT] <;> simp

theorem body (quote : Quote q) : Body c q src rest ↔
    src = q::rest ∨ ∃ mid, lexical c (charNT q) src mid ∧ Body c q mid rest := by
  have rows : productions c (charsNT q) =
      [⟨[],[.call (charNT q) [],.opt (.call (charsNT q) [])],.always⟩] := by
    rcases quote with rfl|rfl <;> rfl
  rw [Body,optional]
  exact or_congr Iff.rfl ((singleton rows).trans (seq _))

theorem longest (quote : Quote q) (split : src = tail ++ rest)
    (unique : ∀ t, Body c q src t ↔ t = rest) :
    Longest c g (q::src) (q::tail) rest := by
  refine ⟨by rw [split]; rfl,by simp,(only quote).mpr ((string_iff quote).mpr ((unique _).mpr rfl)),
    ?_,fun h => False.elim (ParseFailure.Closed.noLexical (closed c quote) (by decide) h)⟩
  intro other read
  rw [only quote,string_iff quote,unique] at read
  exact Nat.le_of_eq (congrArg List.length read.symm)

end Ecma262.Grammar.TokenAudit.FastString
