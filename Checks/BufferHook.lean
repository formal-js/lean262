import Checks.ArrayBuffer

namespace Checks.BufferHook
open Ecma262 Ecma262.Runtime Checks.ArrayBuffer
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {h : Heap} {o : ObjectId}

def localHost : Host where
  canAllocate := fun _ _ _ => false
  resizeBuffer := fun obj n => do
    if n ≠ 3 then return false
    setBufferSlots obj (localSlots [77,0,0])
    return true

/-- The default allocation path would fail. The handled branch returns
without attempting it or replacing the host's data block. -/
theorem handled_resize (δ : Dispatch) (r : Realm) (present : h.objects o = some (localCell [77])) :
    Runs {δ with host := localHost} h
      (resizeArrayBuffer r (.object o) (.number (Number.ofInt 3)))
      (h.set o (localCell [77,0,0])) (.ok .undefined) := by
  refine .step (.read present) (.step (.read present) (.step .resolve (.step .resolve ?_)))
  refine .step (.resizeBuffer (h' := h.set o (localCell [77,0,0])) (out := .ok true) ?_ ?_) .done
  · exact .step (.read present) (.step (.write present) .done)
  · refine ⟨True.intro,?_,localSlots [77,0,0],?_,rfl,fun _ => rfl⟩
    · simp [Heap.set,localCell,localSlots,BufferSlots.detached]
    · rw [Runtime.BufferHook.slots,Heap.get_set]; rfl

theorem resize_throw (δ : Dispatch) (r : Realm) (present : h.objects o = some (localCell [77]))
    (err : Value) :
    Runs {δ with host := {resizeBuffer := fun _ _ => .fail (.thrown err)}} h
      (resizeArrayBuffer r (.object o) (.number (Number.ofInt 3))) h (.error (.thrown err)) := by
  refine .step (.read present) (.step (.read present) (.step .resolve (.step .resolve ?_)))
  refine .step (.resizeBuffer .done ⟨True.intro,rfl,localSlots [77],?_,rfl,by simp⟩) .done
  rw [Runtime.BufferHook.slots,present]; rfl

def sharedHost (block : Nat) : Host where
  canAllocate := fun _ _ _ => false
  growBuffer := fun _ n => do
    if n > 4 then return ← .raise .rangeError
    setSharedLength (.shared block 8) n
    return true

/-- A candidate with a single SC update. Whether it can coexist with
other agents' grows is checked by Growth.Valid, not a local read oracle. -/
theorem handled_growth (δ : Dispatch) (r : Realm) (present : h.objects o = some (sharedCell d b))
    (empty : h.memoryEvents = []) :
    let entry : MemoryEntry := ⟨.write ⟨b,0,8⟩ .sc true (encodeLength 1 true),[]⟩
    Runs {δ with host := sharedHost b} h (growSharedArrayBuffer r (.object o) (.number Number.one))
      {h with memoryEvents := [entry], growthCalls := ⟨b,1,0,1,some 0⟩ :: h.growthCalls} (.ok .undefined) := by
  intro entry
  refine .step (.read present) ?_
  let next := {h with memoryEvents := h.memoryEvents ++ [entry]}
  have g : Runtime.BufferHook.Grow true o 1 h next (.ok true)
      {h with memoryEvents := [entry], growthCalls := ⟨b,1,0,1,some 0⟩ :: h.growthCalls} := by
    have slot : Runtime.BufferHook.slots h o = (sharedCell d b).buffer := by
      rw [Runtime.BufferHook.slots,present]; rfl
    have ok := Runtime.BufferHook.Grow.observed (little := true) (h := h) (next := next)
      (obj := o) (length := 1) (out := .ok true) (block := b) (maximum := 4) (index := some 0)
      (b := {data := some (.shared d 4),byteLengthBlock := some (.shared b 8),maxByteLength := some 4})
      slot rfl rfl (by decide) (.inl rfl)
      ⟨rfl,by simp [empty],entry,by simp [next,empty],.inl ⟨true,rfl⟩⟩
    simpa only [next,empty,List.nil_append,List.length_nil,List.length_cons] using ok
  exact .step (.growBuffer (.step .agent (.step (.recordWrite rfl) .done)) g) .done

end Checks.BufferHook
