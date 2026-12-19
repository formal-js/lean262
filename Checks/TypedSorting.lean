import Ecma262.Runtime.TypedSorting

namespace Checks.TypedSorting
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Sort
open TypedSorting ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h z : Heap} {o cb : ObjectId} {recv x y : Value} {e : Abrupt}

/-- Comparator rejection occurs without touching even an object receiver. -/
example (copy : Bool) :
    Runs δ h (sortBuiltin r true copy recv .null) h (.error (.fault .typeError)) := by
  cases copy <;> exact .done

example :
    TypedFn.compareNumbers .negZero .zero = Number.one.unaryMinus ∧
    TypedFn.compareNumbers .zero .negZero = Number.one ∧
    TypedFn.compareNumbers (.inf false) .nan = Number.one.unaryMinus ∧
    TypedFn.compareNumbers .nan .nan = Number.zero := by decide +kernel

example (n : Int) :
    Runs δ h (TypedFn.compareObserved r .undefined (.bigint (2^62+n)) (.bigint (2^62+n+1)))
      h (.ok ⟨Number.one.unaryMinus,none⟩) := by
  rw [default_program _ (.inr ⟨_,_,rfl,rfl⟩)]
  simp only [table,sign,ite_eq_left (show 2^62+n < 2^62+n+1 by omega)]
  exact .done

example (call : dispatchCall δ (.object cb) .undefined [x,y] h z (.ok (.number .nan))) :
    Runs δ h (TypedFn.compareObserved r (.object cb) x y) z (.ok ⟨.zero,none⟩) := by
  change run δ _ _ _ _
  rw [compare_eq,compare_user (by nofun)]
  exact .inl ⟨_,_,call,.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩⟩

example (call : dispatchCall δ (.object cb) .undefined [x,y] h z (.ok (.number .negZero))) :
    Runs δ h (TypedFn.compareObserved r (.object cb) x y) z (.ok ⟨.negZero,none⟩) := by
  change run δ _ _ _ _
  rw [compare_eq,compare_user (by nofun)]
  exact .inl ⟨_,_,call,.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩⟩

example (call : dispatchCall δ (.object cb) .undefined [x,y] h z (.error e)) :
    Runs δ h (TypedFn.compareObserved r (.object cb) x y) z (.error e) := by
  change run δ _ _ _ _
  rw [compare_eq,compare_user (by nofun)]
  exact .inr ⟨_,call,rfl⟩

example (call : dispatchCall δ (.object cb) .undefined [x,y] h z (.ok (.bigint 0))) :
    Runs δ h (TypedFn.compareObserved r (.object cb) x y) z (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [compare_eq,compare_user (by nofun)]
  exact .inl ⟨_,_,call,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩⟩

private def sample : List Value :=
  [.number .nan,.number .zero,.number .negZero,.number .nan,.number (.inf false)]

local instance : NeZero sample.length := ⟨by decide +kernel⟩

/-- The default policy's concrete execution puts the two NaN
occurrences last, retaining their relative order. -/
example :
    ∃ π : Permutation sample.length,
      compared δ StableSort.policy r o .undefined sample h h (.ok (permute sample π)) ∧
      π.position 2 < π.position 1 ∧ π.position 1 < π.position 4 ∧
      π.position 4 < π.position 0 ∧ π.position 0 < π.position 3 := by
  have uniform : Uniform sample := by
    apply TypedSorting.uniform (e := .float .binary64)
    intro v mem
    simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact ⟨.number _,rfl,rfl⟩
  obtain ⟨π,done,ok⟩ := concrete_complete (δ := δ) (r := r) (o := o) (start := h) uniform
  exact ⟨π,done,zeros ok 2 1 rfl rfl,
    numbered (x := .zero) (y := .inf false) ok 1 4 rfl rfl (.inl (by decide +kernel)),
    nan_last (x := .inf false) ok 4 0 rfl rfl (.inl (by nofun)),
    nan_last (x := .nan) ok 0 3 rfl rfl (.inr (by decide +kernel))⟩

end Checks.TypedSorting
