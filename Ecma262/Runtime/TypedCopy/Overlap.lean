module

public import Ecma262.Runtime.TypedCopy.Copy

@[expose] public section

namespace Ecma262.Runtime.TypedCopy.Overlap
open ReferenceRecords TypedMoves Memory
open TypedConstructors (instanceCell localBuffer currentRealm)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h f : Heap} {obj src dest buf : ObjectId}
    {x y : Fin 256} {tail : Bytes} {i n : Nat}

def part (i : Nat) (x : Fin 256) (tail : Bytes) := List.replicate i x ++ x::tail

theorem forward :
    replaceBytes (part i x (y::tail)) (1+i) [x] = part (i+1) x tail := by
  have step : part i x (y::tail) = List.replicate (i+1) x ++ y::tail := by
    simp [part,List.replicate_succ',List.append_assoc]
  rw [step,replaceBytes,Nat.add_comm 1 i,List.take_left' List.length_replicate,
    ← List.drop_drop,List.drop_left' List.length_replicate]
  simp [part]

/-- The destination starts one byte after the source. The copy in slice
always traverses forward. With these overlapping views the next source
byte has just been overwritten by the preceding step. -/
theorem propagate (found : h.objects buf = some (localBuffer r .u8 n (part i x tail))) :
    ∃ final, ArrayMoves.Prefix (byteAt δ buf buf 0 1 (n-1) false) i tail.length h final ∧
      final.objects buf = some (localBuffer r .u8 n (List.replicate (i+tail.length+1) x)) ∧
      ∀ other, other ≠ buf → final.objects other = h.objects other := by
  induction tail generalizing h i with
  | nil =>
    refine ⟨_,.nil,?_,fun _ _ => rfl⟩
    simpa only [List.length_nil,Nat.add_zero,List.replicate_succ',part] using found
  | cons y ys ih =>
    let b : BufferSlots := {data := some (.localBytes (part i x (y::ys))),byteLength := 1*n}
    let mid := h.set buf (localBuffer r .u8 n (part (i+1) x ys))
    have read : (part i x (y::ys)).drop (0+i) = x::y::ys := by
      rw [Nat.zero_add,part,List.drop_left' List.length_replicate]
    have room : 1+i+1 ≤ (part i x (y::ys)).length := by simp [part]; omega
    have first : byteAt δ buf buf 0 1 (n-1) false i h mid (.ok ()) := by
      refine .inl ⟨_,_,Uint8Audit.readByte (δ := δ) (b := b) found rfl rfl read,?_⟩
      have write := Uint8Audit.writeByte (δ := δ) (b := b) found rfl rfl room x
      rw [forward] at write
      exact write
    obtain ⟨z,rest,final,others⟩ := ih (h := mid) (i := i+1) (Heap.get_set ..)
    refine ⟨_,.cons first rest,?_,fun o ne => (others o ne).trans (Heap.get_other _ _ _ _ ne)⟩
    rwa [List.length_cons,show i+ys.length.succ+1 = i+1+ys.length+1 by omega]

end Ecma262.Runtime.TypedCopy.Overlap
