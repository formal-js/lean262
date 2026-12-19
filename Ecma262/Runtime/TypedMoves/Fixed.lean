module

public import Ecma262.Runtime.TypedMoves.Invalidation
public import Ecma262.Runtime.TypedMoves.Local

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords TypedIndex TypedConstructors Memory Buffer
open ArrayMoves (clamped finishAt offset backward span)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2200

def fixed (o b : ObjectId) (e : Element) (n : Nat) : TypedWitness :=
  ⟨o,fixedTypedArray b e 0 n,some (e.size * n)⟩

variable {h final : Heap} {r : Realm} {δ : Dispatch} {e : Element} {o b : ObjectId}
  {n src dst last i : Nat} {xs : Bytes} {num : Numeric}

theorem fixed_bounds (data : Local h r e o b n xs) :
    bounds δ o h h (.ok (fixed o b e n)) := by
  rw [← run_bounds]
  change Runs _ _ _ _ _
  refine .step (.read data.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,BufferConstructors.filled]
  refine .step .resolve (.step (.read data.backing) ?_)
  simp only [Program.bind,localBuffer,BufferConstructors.filled]
  refine .step .resolve ?_
  have valid : (fixed o b e n).outOfBounds = false := by
    simp [fixed,TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  change Runs δ h (if (fixed o b e n).outOfBounds then _ else _) _ _
  rw [ite_eq_right (by simp [valid])]
  exact .done

theorem absolute (r : Realm) (h : Heap) (small : n < 2^53) (le : i ≤ n) :
    clamped δ r (ArrayFn.number i) n h h (.ok i) := by
  obtain ⟨m,eq⟩ := Index.representable i (by omega)
  have cvt : toIntegerOrInfinity r.options (ArrayFn.number i) = .done (.finite i) := by
    rw [ArrayFn.number,Index.exact_integer eq]
    have bits : (Number.finite false m).intForBits = i := by
      rw [Number.intForBits,eq,Nat.mul_div_cancel i (by decide : 0 < Number.scale)]
      rfl
    exact congrArg (fun z => Eval.done (Extended.finite z)) bits
  simp only [clamped,cvt,OperatorsAudit.coercion,followed_success,ArrayMoves.clamp,
    ite_eq_right (by omega : ¬ (i : Int) < 0),Int.toNat_natCast,Nat.min_eq_left le]
  exact ⟨rfl,rfl⟩

theorem endAt (r : Realm) (h : Heap) (small : n < 2^53) (le : i ≤ n) :
    finishAt δ r (ArrayFn.number i) n h h (.ok i) := by
  rw [finishAt,ite_eq_right (by simp [ArrayFn.number])]
  exact absolute r h small le

/-- Exact bytes for an arbitrary in-bounds call on a fixed local array.
This includes byte encodings of NaNs and signed zeros, independent of
the host's floating-point NaN encoding policy. -/
theorem copy_fixed (data : Local h r e o b n xs) (small : n < 2^53)
    (left : src ≤ n) (right : dst ≤ n) (finish : last ≤ n) :
    let count := min (last-src) (n-dst) * e.size
    let ys := replaceBytes xs (dst*e.size) ((xs.drop (src*e.size)).take count)
    ∃ z, Runs δ h (TypedFn.copyWithin r (.object o) (ArrayFn.number dst)
      (ArrayFn.number src) (ArrayFn.number last)) z (.ok (.object o)) ∧
      Local z r e o b n ys := by
  intro count ys
  let k := min (last-src) (n-dst)
  have room (j : Nat) (bound : j + k ≤ n) : j * e.size + count ≤ xs.length := by
    rw [data.count,Nat.mul_comm e.size]
    exact (Nat.add_mul j k e.size) ▸ Nat.mul_le_mul_right e.size bound
  have read := room src (by unfold k; omega)
  have write := room dst (by unfold k; omega)
  have valid : validate δ (.object o) h h (.ok (fixed o b e n)) := fixed_bounds data
  have to := absolute (δ := δ) r h small right
  have first := absolute (δ := δ) r h small left
  have stop := endAt (δ := δ) r h small finish
  by_cases empty : k = 0
  · have old : ys = xs := by
      have zero : count = 0 := by change k * e.size = 0; rw [empty,Nat.zero_mul]
      simp [ys,zero,replaceBytes]
    rw [old]
    have le : span n src dst last ≤ 0 := by unfold span; unfold k at empty; omega
    exact ⟨_,copy_skip valid to first stop le,data⟩
  have amount : bytes (fixedTypedArray b e 0 n) k n src dst = count := by
    rw [bytes,retained_nat]
    have le : k ≤ min (n-src) (n-dst) := by unfold k; omega
    rw [Nat.min_eq_left le]
    rfl
  obtain ⟨z,move,back,others⟩ := local_copy (δ := δ) data.backing
    (b := {data := some (.localBytes xs),byteLength := e.size*n}) rfl rfl read write
  have len : ((xs.drop (src*e.size)).take count).length = count := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  refine ⟨z,?_,data.distinct,(others o data.distinct).trans data.view,back,
    (DataBlocks.replace_length (by rw [len]; exact write)).trans data.count⟩
  change run δ _ _ _ _
  rw [copyWithin_eq]
  refine .inl ⟨_,_,valid,.inl ⟨_,_,to,.inl ⟨_,_,first,.inl ⟨_,_,stop,?_⟩⟩⟩⟩
  dsimp only [copyRest]
  rw [ArrayMoves.span_nat,show (fixed o b e n).length = n by rfl,ite_eq_left (show min (last - src) (n - dst) > 0 from Nat.pos_of_ne_zero empty)]
  refine .inl ⟨_,_,fixed_bounds (δ := δ) data,.inl ⟨z,(),?_,rfl,rfl⟩⟩
  change copyRange δ (fixedTypedArray b e 0 n) k n src dst _ _ _
  rw [copyRange,amount]
  simp only [typedPosition,fixedTypedArray,Nat.add_zero]
  rw [← copy_bytes]
  exact move

end Ecma262.Runtime.TypedMoves
