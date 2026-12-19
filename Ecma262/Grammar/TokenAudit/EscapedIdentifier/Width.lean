module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Leading
public import Ecma262.Grammar.TokenAudit.FastString.Unicode

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.EscapedName
open LexicalAudit RawName
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

variable {b : Bool} {k : Nat}

/-- Additional source characters after the leading one. No decoded
IdentifierStartChar/IdentifierPartChar test belongs on the escape branch. -/
def width (b : Bool) (p : CodePoint) (src : Source) : Option Nat :=
  if p = 92 then
    match src with
    | 117::tail => (FastString.unicodeWidth tail).map (·+1)
    | _ => none
  else if allowed b p then some 0 else none

/-- Both grammar alternatives consume a unique prefix when present. -/
theorem width_exact (hit : width b p src = some k) (c : Config) :
    ∃ part tail : Source, src = part ++ tail ∧ k = part.length ∧
      ∀ t, lexical c (letter b) (p::src) t ↔ tail = t := by
  unfold width at hit
  split at hit
  · rename_i slash
    subst p
    split at hit <;> try contradiction
    rename_i tail
    obtain ⟨n,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨ds,rfl,rest,rfl,read⟩ := (FastString.unicode_exact (c := c)).mp found
    refine ⟨117::ds,rest,rfl,rfl,fun t => ?_⟩
    rw [escaped,FastString.unicode_unique found,List.drop_left]
  · rename_i no
    split at hit <;> try contradiction
    rename_i yes
    cases hit
    refine ⟨[],src,rfl,rfl,fun t => ?_⟩
    rw [raw b no,←allowed_eq,and_iff_right yes,eq_comm]

theorem width_present (read : lexical c (letter b) (p::src) rest) :
    ∃ n, width b p src = some n := by
  unfold width
  split
  · rename_i slash
    subst p
    rw [escaped] at read
    obtain ⟨tail,rfl⟩ := unicode_start read
    obtain ⟨chunk,_,eq⟩ := FastString.unicode_span read
    simp [eq]
  · rename_i no
    have yes := ((raw b no).mp read).1
    simp [allowed_eq,yes]

theorem width_absent (miss : width b p src = none) :
    ¬lexical c (letter b) (p::src) rest := by
  intro read
  obtain ⟨n,h⟩ := width_present read
  rw [miss] at h
  contradiction

end Ecma262.Grammar.TokenAudit.EscapedName
