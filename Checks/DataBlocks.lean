import Ecma262.Runtime.DataBlocks.Loop
import Ecma262.Runtime.DataBlocks.Events

namespace Checks.DataBlocks
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DataBlocks

variable (δ : Dispatch) (h : Heap)

example : Runs δ h (createByteDataBlock (2^53)) h (.error (.fault .rangeError)) :=
  (create _).mpr ⟨rfl,by simp⟩

example (id : Nat) (allowed : δ.host.canAllocate h 0 true = true) (free : h.sharedBlocks id = none) :
    Runs δ h (createSharedByteDataBlock 0) (install h id 0) (.ok (.shared id 0)) := by
  apply (create_shared _).mpr
  rw [ite_eq_left allowed]
  exact ⟨id,free,by simp [initialized,emit_nil],rfl⟩

/-- Distinct source and target identities can have exactly the same
contents. Only the second one changes, including for overlapping offsets. -/
theorem separate (δ : Dispatch) (h : Heap) (s : Store) (a : s 0 = some [1,2,3]) (b : s 1 = some [1,2,3]) :
    CopyLoop 0 1 s 0 1 2 (update s 1 [1,1,2]) ∧
      update s 1 [1,1,2] 0 = some [1,2,3] := by
  refine ⟨(local_iff (δ := δ) (h := h) s _ (by decide) a b (by decide) (by decide)).mpr
    ⟨[1,1,2],?_,rfl⟩,(other s _ (by decide)).trans a⟩
  exact .done

theorem ordered (x y : Fin 256) :
    Runs δ h (copyDataBlockBytes (.shared 42 3) 1 (.shared 17 8) 6 2)
      (emit h [readEntry 17 6 x,writeEntry 42 1 x,readEntry 17 7 y,writeEntry 42 2 y])
      (.ok (.shared 42 3)) :=
  (shared_copy (by decide) (by decide) (by decide)).mpr ⟨[x,y],rfl,rfl,rfl⟩

theorem into_local (x y : Fin 256) :
    Runs δ h (copyDataBlockBytes (.localBytes [1,2,3,4]) 1 (.shared 17 8) 6 2)
      (emit h [readEntry 17 6 x,readEntry 17 7 y]) (.ok (.localBytes [1,x,y,4])) :=
  (from_shared (by decide) (by decide)).mpr ⟨[x,y],rfl,rfl,rfl⟩

end Checks.DataBlocks
