module

public import Ecma262.Runtime.TypedMoves.Transform

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords TypedIndex TypedConstructors Memory Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

def empty (e : Element) (n : Nat) : Block e n :=
  ⟨DataBlocks.zeros (e.size * n),List.length_replicate⟩

variable {h : Heap} {r : Realm} {e : Element} {o b target buf : ObjectId}
  {n : Nat} {xs : Block e n} {access : SharedAccess}

theorem original (data : Local h r e o b n xs.data)
    (free : h.objects target = none) (unused : h.objects buf = none) :
    Local (finished h r e target buf n) r e o b n xs.data := by
  have kept (j : ObjectId) (c : Cell) (there : h.objects j = some c) :
      (finished h r e target buf n).objects j = some c := by
    have a : j ≠ target := by rintro rfl; rw [there] at free; contradiction
    have b : j ≠ buf := by rintro rfl; rw [there] at unused; contradiction
    simp only [finished,staged,BufferConstructors.ready,BufferConstructors.staged,
      Option.isSome_none,Bool.false_eq_true,ite_false,Heap.get_other _ _ _ _ a,
      Heap.get_other _ _ _ _ b,there]
  exact ⟨data.distinct,kept _ _ data.view,kept _ _ data.backing,data.count⟩

/-- In a standard realm under the default allocation policy, construct
the result via the actual intrinsic and discharge the size check. Both
the result object and its new backing store are distinct from the source. -/
theorem create_same (data : Local h r e o b n xs.data)
    (typed : Record r h e) (buffer : BufferConstructors.Record r h false access)
    (free : h.objects target = none) (unused : h.objects buf = none) (ne : target ≠ buf)
    (fits : e.size * n < 2^53) :
    sameType (ecmaDispatch r) r o n h (finished h r e target buf n) (.ok target) ∧
      Local (finished h r e target buf n) r e target buf n (empty e n).data := by
  have small : n < 2^53 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (width e)) fits
  have run := typed.construct_sized buffer (Sized.number r.options small []) free unused ne fits
  have made : Zeroed (finished h r e target buf n) r e target buf n :=
    ⟨ne,finished_view ..,finished_buffer _ _ _ _ _ _ ne,fits⟩
  have read : slots o h h (.ok (fixedTypedArray b e 0 n)) := by
    rw [← run_slots (δ := ecmaDispatch r)]
    exact Uint8Audit.typedSlots data.view rfl
  refine ⟨.inl ⟨_,_,read,.inl ⟨_,_,Conventions.method_iff.mp run,.inl ⟨_,_,
    fixed_bounds (δ := ecmaDispatch r) made.localBuffer,?_⟩⟩⟩,made.localBuffer⟩
  simp only [show (fixed target buf e n).length = n from rfl,Ecma262.Index.bigint_not_less small,
    show (some false == some true) = false by rfl,Bool.false_eq_true,ite_false]
  exact ⟨rfl,rfl⟩

theorem toReversed_created (data : Local h r e o b n xs.data)
    (typed : Record r h e) (buffer : BufferConstructors.Record r h false access)
    (free : h.objects target = none) (unused : h.objects buf = none) (ne : target ≠ buf)
    (fits : e.size * n < 2^53) :
    ∃ z, Runs (ecmaDispatch r) h (TypedFn.toReversed r (.object o)) z (.ok (.object target)) ∧
      Local z r e o b n xs.data ∧
      Local z r e target buf n (cloned (ecmaDispatch r).host.agent xs (empty e n)).data := by
  have small : n < 2^53 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (width e)) fits
  obtain ⟨same,new⟩ := create_same data typed buffer free unused ne fits
  apply toReversed_fixed (blank := empty e n) data small same (original data free unused) new
  · rintro rfl; rw [data.view] at unused; contradiction
  · rintro rfl; rw [data.backing] at unused; contradiction

end Ecma262.Runtime.TypedMoves
