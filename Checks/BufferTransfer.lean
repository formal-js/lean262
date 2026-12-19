import Ecma262.Runtime.BufferTransfer

namespace Ecma262.Runtime.BufferTransfer
open BufferConstructors
open BufferPublic (publicCall)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1200000

variable {r : Realm} {h z : Heap} {o t : ObjectId} {access : SharedAccess}
    {c : Cell} {b : BufferSlots}

example : (destination [255,0,123,45] 2 (some 4)).data = some (.localBytes [255,0]) := rfl
example : (destination [255,0,123,45] 6 none).data = some (.localBytes [255,0,123,45,0,0]) := rfl
example : (destination [255,0,123,45] 0 (some 4)).data = some (.localBytes []) := rfl

example (ins : Record r h false access) (keep : Bool) :
    Runs (ecmaDispatch r) h (publicCall r false (label keep) .null [.number (.inf false)]) z out ↔
      FaultResult r h .typeError z out :=
  public_reject (recv := .null) ins trivial keep _

example (ins : Record r h false access) (keep : Bool)
    (found : h.objects o = some c) (slot : c.buffer = some b) (shared : b.isShared = true) :
    Runs (ecmaDispatch r) h
      (publicCall r false (label keep) (.object o) [.number (.inf false)]) z out ↔
      FaultResult r h .typeError z out := by
  apply public_reject ins
  exact ⟨_,found,by intro b' other; cases slot.symm.trans other; exact shared⟩

example (ins : Record r h false access) (keep : Bool)
    (found : h.objects o = some c) (slot : c.buffer = some b) (detached : b.data = none) :
    Runs (ecmaDispatch r) h (publicCall r false (label keep) (.object o) [.number (.inf false)]) z out ↔
      FaultResult r h .rangeError z out :=
  detached_infinite ins found slot detached _ _

example (ins : Record r h false access) (keep : Bool)
    (found : h.objects o = some c) (slot : c.buffer = some b)
    (localKind : b.isShared = false) (locked : b.detachKey = some .undefined) :
    Runs (ecmaDispatch r) h (publicCall r false (label keep) (.object o) []) z out ↔
      FaultResult r h .typeError z out :=
  keyed ins found slot localKind (by simp [locked]) (.current) keep

example (ins : Record r h false access)
    (found : h.objects o = some c) (slot : c.buffer = some (localSlots 2 (some 2)))
    (free : h.objects t = none) :
    Runs (ecmaDispatch r) h (publicCall r false (lit "transferToFixedLength")
      (.object o) [.number (.ofInt 3)])
      (finish h o t r.arrayBufferProto c (localSlots 2 (some 2)) [0,0] 3 none)
      (.ok (.object t)) :=
  (contrast (xs := [0,0]) (n := 3) (cap := 2) ins found slot rfl rfl rfl rfl
    (by decide) (by decide) free).2

example (ins : Record r h false access) (space : h.objects o = none)
    (free : h.objects t = none) (distinct : t ≠ o) (keep : Bool) :
    ∃ init last, Runs (ecmaDispatch r) init
      (publicCall r false (label keep) (.object o) [.object o]) last (.ok (.object t)) ∧
      ((last.objects t).bind Cell.buffer).bind BufferSlots.data = some (.localBytes [0]) := by
  obtain ⟨_,_,_,_,call,_,dest⟩ := Reentry.scenario ins space free distinct keep
  exact ⟨_,_,call,by rw [dest]; rfl⟩

end Ecma262.Runtime.BufferTransfer
