import Ecma262.Runtime.BufferConstructors

namespace Checks.BufferConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.BufferConstructors
open Sharing
open WeakConstructors (enter)

set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {s : Bool} {access : SharedAccess}
  {o err opts : ObjectId} {i d : Nat} {c : Cell} {b : BufferSlots}
  {δ : Dispatch}

example (installed : Record r h s access) (fresh : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch r) h (call (.object (ctor s r)) .undefined args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  installed.reject_call fresh _ _

example (installed : Record r h s access) (limit : h.objects opts = some (optionCell 3))
    (fresh : h.objects err = none) :
    Runs (ecmaDispatch r) h (construct (ctor s r) (arguments 4 opts))
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) :=
  installed.tooLong limit fresh (by decide) (by decide)

example (installed : Record r h false access) (limit : h.objects opts = some (optionCell 8))
    (fresh : h.objects o = none) :
    let last := ready h o r.arrayBufferProto 3 (some 8)
    Runs (ecmaDispatch r) h (construct r.arrayBufferConstructor (arguments 3 opts)) last (.ok o) ∧
    Runs (ecmaDispatch r) last (get o (key "byteLength")) last (.ok (.number (Number.ofInt 3))) :=
  installed.new_length limit fresh (n := 3) (by decide) (by decide)

example (installed : Record r h true (.nonconcurrent false)) (fresh : h.objects o = none)
    (unused : h.sharedBlocks d = none) :
    let last := fixedReady h o r.sharedArrayBufferProto d 3
    StandardObjects.own h r.globalObject (key "SharedArrayBuffer") = none ∧
    Runs (ecmaDispatch r) h (construct r.sharedArrayBufferConstructor [.number (Number.ofInt 3)])
      last (.ok o) ∧
    Runs (ecmaDispatch r) last (get o (key "byteLength")) last (.ok (.number (Number.ofInt 3))) :=
  ⟨installed.global,installed.shared_length (n := 3) fresh (by decide) unused⟩

/-- A host can supply two bytes and refuse the subsequent eight-byte
reservation. The local data have already been installed at this point. -/
private def twoBytes : Host := {canAllocate := fun _ n _ => decide (n ≤ 2)}

theorem secondRefused (installed : Record r h false access)
    (limit : h.objects opts = some (optionCell 8)) (fresh : h.objects o = none)
    (space : h.objects err = none) (apart : err ≠ o) :
    let last := staged h o r.arrayBufferProto 2 (some 8)
    Runs (ecmaDispatch r {} twoBytes) h (construct r.arrayBufferConstructor (arguments 2 opts))
      (last.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) := by
  let start := enter h r r.arrayBufferConstructor
  let last := staged start o r.arrayBufferProto 2 (some 8)
  have room : last.objects err = none := by simp [last,staged,start,Heap.set,enter,apart,space]
  apply installed.fault (nt := none) (err := .rangeError) room
  apply with_option (h := start) (n := 2) limit (by decide) (by decide)
  exact reserve_refused (n := 2) (cap := 8) installed.direct fresh (by decide) (by decide) rfl rfl

theorem sharedSecondRefused (installed : Record r h true access)
    (limit : h.objects opts = some (optionCell 2)) (fresh : h.objects o = none)
    (unused : h.sharedBlocks d = none) (space : h.objects err = none) (apart : err ≠ o) :
    let last := Allocation.reserved h o r.sharedArrayBufferProto d 2
    Runs (ecmaDispatch r {} twoBytes) h (construct r.sharedArrayBufferConstructor (arguments 1 opts))
      (last.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) := by
  let start := enter h r r.sharedArrayBufferConstructor
  let last := Allocation.reserved start o r.sharedArrayBufferProto d 2
  have room : last.objects err = none := by
    simp [last,Allocation.reserved,start,Heap.set,enter,apart,space,
      DataBlocks.initialized,DataBlocks.install,DataBlocks.emit]
  apply installed.fault (nt := none) (err := .rangeError) room
  apply with_option (h := start) (n := 1) limit (by decide) (by decide)
  simp only [allocate,ite_true]
  rw [Allocation.implementation]
  exact Allocation.second_failure (n := 1) (cap := 2) (by decide) installed.direct fresh rfl unused rfl

example (installed : Record r h true access) (limit : h.objects opts = some (optionCell 8))
    (fresh : h.objects o = none) (unused : h.sharedBlocks d = none)
    (other : h.sharedBlocks i = none) (ne : i ≠ d) :
    Runs (ecmaDispatch r) h (construct r.sharedArrayBufferConstructor (arguments 3 opts))
      (Allocation.ready (ecmaDispatch r) h o r.sharedArrayBufferProto d 8 i 3) (.ok o) :=
  installed.new_growable limit fresh (n := 3) (by decide) (by decide) unused other ne

private def src : BufferSlots :=
  {data := some (.localBytes [19,43]),byteLength := 2,maxByteLength := some 8}

example (r : Realm) (found : h.objects o = some c) (slot : c.buffer = some src) :
    Runs (ecmaDispatch r) h (resizeArrayBuffer r (.object o) (.number (Number.ofInt (4 : Nat))))
      (Resize.store h o c src [19,43] 4) (.ok .undefined) ∧
    (Resize.updated src [19,43] 4).data = some (.localBytes [19,43,0,0]) ∧
    (Resize.updated src [19,43] 1).data = some (.localBytes [19]) := by
  refine ⟨?_,rfl,rfl⟩
  erw [Resize.standard_iff found slot (xs := [19,43]) rfl rfl (cap := 8) rfl
    (n := 4) (by decide) rfl,ite_eq_left ⟨by decide,rfl⟩]
  exact ⟨rfl,rfl⟩

example (r : Realm) (found : h.objects o = some c) (slot : c.buffer = some src) :
    Runs (ecmaDispatch r {} twoBytes) h (resizeArrayBuffer r (.object o) (.number (Number.ofInt (4 : Nat))))
      h (.error (.fault .rangeError)) := by
  erw [Resize.standard_iff found slot (xs := [19,43]) rfl rfl (cap := 8) rfl
    (n := 4) (by decide) rfl,ite_eq_right (fun pair => Bool.noConfusion
      (show false = true from pair.2))]
  exact ⟨rfl,rfl⟩

example : detachKeyMatches none (some .undefined) = false ∧
    detachKeyMatches (some (.number .nan)) (some (.number .nan)) = true ∧
    detachKeyMatches (some (.number .zero)) (some (.number .negZero)) = false := by decide

example {msg : Payload} (r : Realm) (present : msg.Available h o)
    (grow : msg.lengthBlock = some i) (cap : msg.capacity = 8) :
    let q := Growth.request (ecmaDispatch r) msg i 6
    let seen := q.read h 2
    Runs (ecmaDispatch r) h (growSharedArrayBuffer r (.object o) (.number (Number.ofInt 6)))
      (q.swap seen 2) (.ok .undefined) ∧
    Runs (ecmaDispatch r {} twoBytes) h (growSharedArrayBuffer r (.object o) (.number (Number.ofInt 6)))
      seen (.error (.fault .rangeError)) := by
  have success := Growth.first (δ := ecmaDispatch r) (k := 2) (n := 6)
    r present grow (by decide) rfl (by decide)
  have failed := Growth.first (δ := ecmaDispatch r {} twoBytes) (k := 2) (n := 6)
    r present grow (by decide) rfl (by decide)
  simp only [cap,ite_eq_right (by decide : ¬(6 = 2)),
    ite_eq_right (by decide : ¬(6 < 2 ∨ 8 < 6))] at success failed
  exact ⟨success,failed⟩

end Checks.BufferConstructors
