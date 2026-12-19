module

public import Ecma262.Grammar.TriviaAudit.Multi

@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Tail-recursive search for the first closing comment delimiter. -/
def closeAt (n : Nat) : Source → Option Nat
  | [] => none
  | p :: rest =>
    if p = 42 ∧ rest.head? = some 47 then some n else closeAt (n+1) rest

theorem closeAt_spec {src : Source} {n last : Nat} (found : closeAt n src = some last) :
    ∃ chunk rest : Source, src = chunk ++ 42::47::rest ∧
      Open chunk ∧ last = n + chunk.length := by
  induction src generalizing n with
  | nil => contradiction
  | cons p src ih =>
    rw [closeAt] at found
    split at found
    · rename_i hit
      obtain ⟨rfl,head⟩ := hit
      cases src with
      | nil => contradiction
      | cons q rest =>
        cases head
        cases found
        refine ⟨[],rest,rfl,?_,rfl⟩
        intro l r eq
        cases l <;> contradiction
    · rename_i miss
      obtain ⟨chunk,rest,eq,clean,len⟩ := ih found
      refine ⟨p::chunk,rest,by rw [eq];rfl,?_,by simp;omega⟩
      rintro (_|⟨q,l⟩) r bad
      · obtain ⟨rfl,rfl⟩ := List.cons.inj bad
        exact miss ⟨rfl,by rw [eq]; rfl⟩
      · exact clean l r (List.cons.inj bad).2

theorem closeAt_split {src : Source} {n : Nat} (found : closeAt 0 src = some n) :
    src = src.take n ++ 42::47::src.drop (n+2) ∧ Open (src.take n) := by
  obtain ⟨chunk,rest,rfl,clean,len⟩ := closeAt_spec found
  rw [Nat.zero_add] at len
  subst n
  simp [clean]

def linePart (p : CodePoint) : Bool := !containsLT [p]

theorem linePart_spec (s : Source) :
    containsLT (s.takeWhile linePart) = false ∧ EndLine (s.dropWhile linePart) := by
  induction s with
  | nil => exact ⟨rfl,trivial⟩
  | cons p s ih =>
    cases test : containsLT [p] with
    | true =>
      have bad : linePart p = false := by simp [linePart,test]
      simp only [List.takeWhile,List.dropWhile,bad]
      exact ⟨rfl,point.mp test⟩
    | false =>
      have good : linePart p = true := by simp [linePart,test]
      simp [List.takeWhile,List.dropWhile,good,cons,test,ih]

end Ecma262.Grammar.TriviaAudit
