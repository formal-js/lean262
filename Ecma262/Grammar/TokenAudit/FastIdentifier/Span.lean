module

public import Ecma262.Grammar.TokenAudit.FastIdentifier.Ascii

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.RawName
open LexicalAudit
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

structure Split (src : Source) where
  chunk : Source
  rest : Source
  parts : src = chunk ++ rest
  clean : Clean chunk
  stop : Boundary rest

theorem span_spec (acc : Source) (before : Clean acc)
    (eq : List.span.loop (allowed false) tail acc = (chunk,rest))
    (endPos : rest.head? ≠ some 92) :
    acc.reverse ++ tail = chunk ++ rest ∧ Clean chunk ∧ Boundary rest := by
  induction tail generalizing acc with
  | nil =>
    simp only [List.span.loop,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨rfl,fun x h => before x (List.mem_reverse.mp h),True.intro⟩
  | cons x xs ih =>
    rw [List.span.loop] at eq
    cases yes : allowed false x <;> simp only [yes] at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨rfl,fun y h => before y (List.mem_reverse.mp h),
        fun h => endPos (by rw [h]; rfl), (allowed_eq false x).symm.trans yes⟩
    · have prev : Clean (x::acc) := by
        intro y h
        rcases List.mem_cons.mp h with rfl|inAcc
        · rwa [←allowed_eq]
        · exact before _ inAcc
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih _ prev eq

/-- A single tail-recursive pass. Stop only at EOF or a character that
cannot begin an IdentifierPart. A backslash defers the entire lexeme. -/
def scan (src : Source) : Option (Split src) :=
  match eq : src.span (allowed false) with
  | (chunk,rest) =>
    if no : rest.head? ≠ some 92 then
      have h := span_spec (tail := src) [] (by intro _ bad; contradiction) eq no
      some ⟨chunk,rest,h.1,h.2.1,h.2.2⟩
    else none

private theorem span_complete (ok : Clean chunk) (stop : Boundary rest) (acc : Source) :
    List.span.loop (allowed false) (chunk ++ rest) acc = (acc.reverse ++ chunk,rest) := by
  induction chunk generalizing acc with
  | nil =>
    cases rest with
    | nil => simp [List.span.loop]
    | cons y ys =>
      have no := (allowed_eq false y).trans stop.2
      simp [List.span.loop,no]
  | cons x xs ih =>
    have yes := (allowed_eq false x).trans (ok x (.head _))
    simp only [List.cons_append,List.span.loop,yes]
    rw [ih (fun _ h => ok _ (.tail x h))]
    simp

theorem scan_complete (ok : Clean chunk) (stop : Boundary rest) :
    ∃ result, scan (chunk ++ rest) = some result ∧ result.chunk = chunk ∧ result.rest = rest := by
  have yes : (chunk ++ rest).span (allowed false) = (chunk,rest) := span_complete ok stop []
  have no : rest.head? ≠ some 92 := by
    cases rest with
    | nil => simp
    | cons x xs => exact fun h => stop.1 (Option.some.inj h)
  unfold scan
  split
  rename_i eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (yes.symm.trans eq)
  rw [dite_eq_left no]
  exact ⟨_,rfl,rfl,rfl⟩

end Ecma262.Grammar.TokenAudit.RawName
