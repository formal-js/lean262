module

public import Ecma262.Runtime.WeakConstructors.Registry

@[expose] public section

namespace Ecma262.Runtime.WeakConstructors
open CollectionKeys.Methods WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h final : Heap} {o : ObjectId} {c : Cell}
  {slots : FinalizationSlots} {target held token recv : Value}

def registration (target held token : Value) : FinalizationCell :=
  ⟨some target,held,if token = .undefined then none else some token⟩

def append (h : Heap) (o : ObjectId) (c : Cell) (slots : FinalizationSlots)
    (cell : FinalizationCell) :=
  h.set o {c with finalization := some {slots with cells := slots.cells ++ [cell]}}

def allowed (h : Heap) (target held token : Value) :=
  Identity.language h target && !target.sameValue held &&
    (Identity.language h token || token == .undefined)

theorem primitive (primitive : ∀ o, recv ≠ .object o) :
    weakRefPrototypeDeref recv = .raise .typeError ∧
    finalizationRegister recv target held token = .raise .typeError ∧
    finalizationUnregister recv token = .raise .typeError := by
  cases recv <;> first | exact ⟨rfl,rfl,rfl⟩ | exact False.elim (primitive _ rfl)

theorem missing (found : h.objects o = some c) (absent : c.finalization = none) :
    Runs δ h (finalizationRegister (.object o) target held token) h (.error (.fault .typeError)) ∧
    Runs δ h (finalizationUnregister (.object o) token) h (.error (.fault .typeError)) := by
  constructor <;> refine .step (.read found) ?_ <;>
    simp only [Program.bind,absent] <;> exact .done

/-- Includes every abrupt branch, registered symbols as targets or
tokens, and the distinction between omitted and present token values.
The registry never appends a target to the agent's kept list. -/
theorem register_iff (found : h.objects o = some c) (slot : c.finalization = some slots) :
    Runs δ h (finalizationRegister (.object o) target held token) final out ↔
      if allowed h target held token then
        final = append h o c slots (registration target held token) ∧ out = .ok .undefined
      else final = h ∧ out = .error (.fault .typeError) := by
  simp only [finalizationRegister,Bind.bind,requireObject,done_bind,read_at found,slot,weak_at,allowed]
  by_cases weak : Identity.language h target = true
  · simp only [weak,ite_true,Bool.true_and]
    by_cases same : target.sameValue held = true
    · simp only [same,ite_true,Bool.not_true,Bool.false_and]
      exact finish
    simp only [Bool.eq_false_iff.mpr same,Bool.false_eq_true,ite_false,Bool.not_false,
      Bool.true_and,weak_at]
    by_cases valid : Identity.language h token = true
    · have present : token ≠ .undefined := by intro eq; subst token; contradiction
      simp only [valid,ite_true,Bool.true_or,pure,done_bind,write_at found,registration,
        append,ite_eq_right present]
      exact finish
    simp only [Bool.eq_false_iff.mpr valid,Bool.false_or,Bool.false_eq_true,ite_false,beq_iff_eq]
    by_cases omitted : token = .undefined
    · simp only [ite_eq_left omitted,pure,done_bind,write_at found,registration,append]
      exact finish
    · simp only [ite_eq_right omitted]
      exact finish
  · simp only [Bool.eq_false_iff.mpr weak,Bool.false_and]
    exact finish

def removed (h : Heap) (o : ObjectId) (c : Cell) (slots : FinalizationSlots) (token : Value) :=
  h.set o {c with finalization := some {slots with cells := withoutToken slots.cells token}}

theorem unregister_iff (found : h.objects o = some c) (slot : c.finalization = some slots) :
    Runs δ h (finalizationUnregister (.object o) token) final out ↔
      if Identity.language h token then
        if ∀ cell ∈ slots.cells, cell.token ≠ some token then
          final = h ∧ out = .ok (.boolean false)
        else final = removed h o c slots token ∧ out = .ok (.boolean true)
      else final = h ∧ out = .error (.fault .typeError) := by
  have test : (withoutToken slots.cells token).length = slots.cells.length ↔
      ∀ cell ∈ slots.cells, cell.token ≠ some token := by
    simp [withoutToken,List.length_filter_eq_length_iff]
  simp only [finalizationUnregister,Bind.bind,requireObject,done_bind,read_at found,slot,weak_at]
  cases valid : Identity.language h token
  · exact finish
  simp only [ite_true]
  by_cases empty : (withoutToken slots.cells token).length = slots.cells.length
  · rw [ite_eq_left empty,ite_eq_left (test.mp empty)]
    exact finish
  · rw [ite_eq_right empty,ite_eq_right (mt test.mpr empty),write_at found]
    exact finish

/-- The list index distinguishes equal repeated registrations.
When a collector clears this registration, its held value and token
are preserved and it is still removable by unregister. -/
theorem registered (found : h.objects o = some c) (slot : c.finalization = some slots)
    (run : Runs δ h (finalizationRegister (.object o) target held token) final (.ok answer)) :
    answer = .undefined ∧ final.keptAlive = h.keptAlive ∧
    WeakModel.targetOf final (o,slots.cells.length) = some target ∧
    (∀ xs jobs, target ∈ xs →
      ∃ d data, (clearHeap final xs jobs).objects o = some d ∧ d.finalization = some data ∧
        data.callback = slots.callback ∧ data.cells[slots.cells.length]? =
          some ⟨none,held,if token = .undefined then none else some token⟩) := by
  have proof := (register_iff found slot).mp run
  split at proof
  · obtain ⟨rfl,eq⟩ := proof
    cases eq
    refine ⟨rfl,rfl,?_,?_⟩
    · simp [WeakModel.targetOf,append,Heap.get_set,registration]
    · intro xs jobs mem
      simp [clearHeap,append,Heap.get_set,clearCell,clearRegistry,registration,clearTarget,Option.filter,mem]
  · cases proof.2

end Ecma262.Runtime.WeakConstructors
