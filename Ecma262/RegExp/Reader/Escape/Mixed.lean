module

public import Ecma262.RegExp.Reader.Escape.Mixed.Lexical

@[expose] public section

/-!
Mixed unquantified regular expressions and their literal spellings.
`Admits` covers concatenations of ordinary pattern characters, wildcards
and beginning / end assertions. In particular there is no constraint on
the number or placement of line terminators or slashes, or on UTF-16
well-formedness. `Flags` allows both Unicode modes with or without Annex B,
and BMP mode with the main grammar.

These theorems concern fresh display by the reader's actual policy.
Excluding its finite candidate list does not exclude all equivalent
regular expressions permitted by EscapeRegExpPattern.
-/
namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar
set_option maxRecDepth 4096

variable {slots : Slots} {s flags : JSString} {annex : Bool}

theorem chosen (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) (ne : slots.source.val ≠ [])
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (displayPattern slots budget).map Subtype.val = some (escaped slots.source size) := by
  rw [selected h ok parsed ne size]
  cases literal slots.source slots.flags budget with
  | isFalse no => rfl
  | isTrue yes => exact congrArg some (Subtype.ext (Printed.unchanged h.valid ok yes).symm)

theorem uniform_bound {xs : Units} (h : Admits xs) :
    (xs.flatMap emit).length ≤ (uniform xs).length := by
  have step (u : Unit16) : (emit u).length ≤ ((hexadecimal u).getD [u]).length := by
    rcases alternatives u with rfl|rfl|rfl|rfl|rfl|⟨e,_⟩
    all_goals first | decide | rw [e]; unfold hexadecimal; split <;> first | exact Nat.le_refl _ | exact (show 1 ≤ 4 by decide) | exact (show 1 ≤ 6 by decide)
  induction xs with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    have tail := ih (fun v mem => h v (.tail _ mem))
    have head : u.val ≠ 92 := fun e => h u (.head _) (e ▸ List.Mem.head _)
    have eq : uniform (u :: xs) = (hexadecimal u).getD [u] ++ uniform xs := by
      cases xs
      · simp [uniform]
      · rw [uniform,ite_eq_right head]
    rw [eq,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add (step u) tail

def Nonuniform (xs : Units) : Prop := ∃ u ∈ xs, u ≠ xs.headD 0

theorem Nonuniform.ne {xs} (h : Nonuniform xs) : xs ≠ [] := by
  rintro rfl
  simp [Nonuniform] at h

theorem no_run (h : Nonuniform s.val) : compressed s = [] := by
  obtain ⟨u,m,diff⟩ := h
  have notAll : ¬s.val.all (· == s.val.headD 0) = true :=
    fun all => diff (eq_of_beq (List.all_eq_true.mp all u m))
  unfold compressed; dsimp only; rw [ite_eq_right (fun e => notAll (Bool.and_eq_true_iff.mp e).2)]

/-- An exact criterion for nonuniform sources in this fragment. The
unchanged source can be lexical only when the transformation fixes it.
The alternative hexadecimal encoding cannot shorten it, and the
single-run fallback is inapplicable. -/
theorem boundary (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (mixed : Nonuniform slots.source.val) (budget : Nat) :
    (displayPattern slots budget).isSome = true ↔
      Escape.parses slots slots.source slots.pattern ∧ (slots.source.val.flatMap emit).length < 2^53 := by
  refine ⟨fun pass => ?_,fun ⟨parsed,size⟩ => (cover h ok size _).mpr parsed⟩
  obtain ⟨valid,out,mem,good⟩ := (displayPattern_iff ..).mp pass
  refine ⟨valid.parsed,?_⟩
  have pos : slots.source.val.isEmpty = false := by simp [mixed.ne]
  rw [candidates,no_run mixed,List.append_nil,pointwise,pos,propose_eq ok] at mem
  rcases List.mem_cons.mp mem with rfl|other
  · rw [Printed.unchanged h.valid ok good.1]
    exact slots.source.property
  obtain ⟨xs,member,eq⟩ := List.mem_filterMap.mp other
  have size : xs.length < 2^53 := by
    rw [fromUnits] at eq
    split at eq <;> first | assumption | contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact size
  · exact Nat.lt_of_le_of_lt (uniform_bound ok) size

/-- The same exact criterion for the total parser and display operation
together, independent of their separate optimization budgets. -/
theorem read_display (h : Flags annex flags) (ok : Admits s.val) (mixed : Nonuniform s.val)
    (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern annex s flags readBudget).val = some tree ∧
      Ready ⟨s,flags,tree,annex⟩ ∧
      ((displayPattern ⟨s,flags,tree,annex⟩ displayBudget).isSome = true ↔
        (s.val.flatMap emit).length < 2^53) := by
  obtain ⟨tree,eq,valid⟩ := reader h ok readBudget
  exact ⟨tree,eq,valid,(boundary h ok mixed displayBudget).trans (and_iff_right valid.parsed)⟩

theorem small (h : Flags annex flags) (ok : Admits s.val) (size : 6 * s.val.length < 2^53)
    (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern annex s flags readBudget).val = some tree ∧
      (displayPattern ⟨s,flags,tree,annex⟩ displayBudget).isSome = true :=
  actual h ok (Nat.lt_of_le_of_lt (expansion _) size) readBudget displayBudget

def separators (n : Nat) : Units := 8232 :: 8233 :: List.replicate n 8233

theorem separator_length (n : Nat) : (separators n).length = n + 2 := by
  simp [separators]

theorem separator_expansion (n : Nat) : ((separators n).flatMap emit).length = 6 * (n + 2) := by
  have aux (m : Nat) : ((List.replicate m 8233).flatMap emit).length = 6 * m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih,
        show (emit 8233).length = 6 from rfl];omega
  simp only [separators,List.flatMap_cons,List.length_append,aux,
    show (emit 8232).length = 6 from rfl,show (emit 8233).length = 6 from rfl]
  omega

theorem separator_input (n : Nat) : Admits (separators n) ∧ Nonuniform (separators n) := by
  refine ⟨?_,8233,.tail _ (.head _),?_⟩
  · intro u mem
    simp only [separators,List.mem_cons,List.mem_replicate] at mem
    rcases mem with rfl|rfl|⟨_,rfl⟩ <;> unfold Simple <;> decide
  · exact (show (8233 : Unit16) ≠ 8232 by decide)

/-- The sixfold upper bound is sharp for the policy. At the very first
UTF-16 length for which that bound exceeds the limit, there is already
a mixed, successfully parsed and compiled source that this policy cannot
display. This is not a claim that the draft forbids a shorter spelling. -/
theorem sharp (h : Flags annex flags) (readBudget displayBudget : Nat) :
    ∃ source tree, Admits source.val ∧ Nonuniform source.val ∧
      source.val.length = (2^53 + 5) / 6 ∧
      (totalParsePattern annex source flags readBudget).val = some tree ∧
      Ready ⟨source,flags,tree,annex⟩ ∧
      (displayPattern ⟨source,flags,tree,annex⟩ displayBudget).isSome = false := by
  suffices witness : ∀ n, n + 2 = (2^53 + 5) / 6 →
      ∃ source tree, Admits source.val ∧ Nonuniform source.val ∧
        source.val.length = (2^53 + 5) / 6 ∧
        (totalParsePattern annex source flags readBudget).val = some tree ∧
        Ready ⟨source,flags,tree,annex⟩ ∧
        (displayPattern ⟨source,flags,tree,annex⟩ displayBudget).isSome = false from
    witness ((2^53 + 5) / 6 - 2) (by decide)
  intro n threshold
  have fits : (separators n).length < 2^53 := by rw [separator_length];omega
  let src : JSString := ⟨separators n,fits⟩
  obtain ⟨ok,mixed⟩ := separator_input n
  obtain ⟨tree,parsed,valid,test⟩ := read_display (s := src) h ok mixed readBudget displayBudget
  refine ⟨src,tree,ok,mixed,(separator_length n).trans threshold,parsed,valid,?_⟩
  apply Bool.eq_false_iff.mpr
  intro pass
  have size := test.mp pass
  change ((separators n).flatMap emit).length < 2^53 at size
  rw [separator_expansion] at size
  omega

end Ecma262.RegExp.Reader.Respell.Mixed
