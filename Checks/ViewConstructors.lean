import Ecma262.Runtime.ViewConstructors

namespace Checks.ViewConstructors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ViewConstructors
open Ecma262.Runtime.BufferConstructors (localSlots)
open Ecma262.Runtime.WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r : Realm} {h base : Heap} {buf o err opt : ObjectId} {access : SharedAccess}

def slots := localSlots 4 (some 10)
def backing (r : Realm) := BufferConstructors.filled r.arrayBufferProto slots
def exampleView (buf : ObjectId) : DataViewSlots := ⟨buf,1,some 2⟩

/-- A nonzero view offset on a new four-byte resizable buffer.
Writing 0x0102 big-endian and reading it little-endian gives 0x0201.
The other bytes retain their initial zeros. -/
theorem roundtrip (data : Installed r h) (arrays : BufferConstructors.Record r h false access)
    (options : h.objects opt = some (BufferConstructors.optionCell 10))
    (free : h.objects buf = none) (other : h.objects o = none) (ne : o ≠ buf) :
    ∃ a b c, Runs (ecmaDispatch r) h
      (construct r.arrayBufferConstructor (BufferConstructors.arguments 4 opt)) a (.ok buf) ∧
      Runs (ecmaDispatch r) a (construct r.dataViewConstructor (arguments buf 1 (some 2))) b (.ok o) ∧
      Success r b c o (.set .u16) [number 0,number 258,.boolean false] .undefined ∧
      Success r c c o (.get .u16) [number 0,.boolean true] (number 513) ∧
      ∃ cell store, c.objects buf = some cell ∧ cell.buffer = some store ∧
        store.data = some (.localBytes [0,1,2,0]) := by
  obtain ⟨allocate,create,pair⟩ := data.new_both arrays options free other ne
    (by decide : 4 ≤ 10) (by decide) (by decide : 1 ≤ 4)
    (limit := some 2) (by intro k eq; cases eq; decide)
  obtain ⟨set,written⟩ := pair.set (k := .u16) (num := .number (.ofInt 258))
    (xs := [0,0,0,0]) rfl rfl (by decide : 0 < 2^53) (start := 1) rfl false rfl
  have stored : (ViewConstructors.written (ecmaDispatch r).host.agent slots [0,0,0,0] 1 .u16
      (.number (.ofInt 258)) false rfl).data = some (.localBytes [0,1,2,0]) := by
    change some (DataBlock.localBytes (replaceBytes [0,0,0,0] 1
      (Buffer.numericToRawBytes ({} : AgentSettings).nan 0 .u16 (.number (.ofInt 258)) false rfl))) = _
    decide +kernel
  have read := written.get (k := .u16) (xs := [0,1,2,0]) stored rfl
    (by decide : 0 < 2^53) (start := 1) rfl true
  exact ⟨_,_,_,allocate,create,set,read,_,_,written.found,written.slot,stored⟩

theorem shrink_then_grow (pair : Pair r base h o (exampleView buf) (backing r) slots) :
    ∃ a b, Runs (ecmaDispatch r) h (resizeArrayBuffer r (.object buf) (number 2)) a (.ok .undefined) ∧
      Runs (ecmaDispatch r) a (get o (key "byteLength")) a (.ok (number 0)) ∧
      Runs (ecmaDispatch r) a (get o (key "byteOffset")) a (.ok (number 0)) ∧
      Runs (ecmaDispatch r) a (resizeArrayBuffer r (.object buf) (number 6)) b (.ok .undefined) ∧
      Runs (ecmaDispatch r) b (get o (key "byteLength")) b (.ok (number 2)) ∧
      Runs (ecmaDispatch r) b (get o (key "byteOffset")) b (.ok (number 1)) := by
  obtain ⟨down,smaller,before⟩ := pair.resize (xs := [0,0,0,0]) rfl rfl (cap := 10) rfl
    (by decide : 2 < 2^53) (by decide)
  obtain ⟨up,_,after⟩ := smaller.resize (xs := [0,0]) rfl rfl (cap := 10) rfl
    (by decide : 6 < 2^53) (by decide)
  exact ⟨_,_,down,before.2.1,before.2.2,up,after.2.1,after.2.2⟩

theorem tracking (pair : Pair r base h o ⟨buf,1,none⟩ (backing r) slots) :
    ∃ a, Runs (ecmaDispatch r) h (resizeArrayBuffer r (.object buf) (number 6)) a (.ok .undefined) ∧
      Runs (ecmaDispatch r) a (get o (key "byteLength")) a (.ok (number 5)) ∧
      Runs (ecmaDispatch r) a (get o (key "byteOffset")) a (.ok (number 1)) := by
  obtain ⟨up,_,after⟩ := pair.resize (xs := [0,0,0,0]) rfl rfl (cap := 10) rfl
    (by decide : 6 < 2^53) (by decide)
  exact ⟨_,up,after.2⟩

theorem detach (pair : Pair r base h o (exampleView buf) (backing r) slots)
    (fresh : h.objects err = none) (k : ViewElement) :
    ∃ a, Runs (ecmaDispatch r) h (detachArrayBuffer buf none) a (.ok ()) ∧
      Runs (ecmaDispatch r) a (get o (key "buffer")) a (.ok (.object buf)) ∧
      Runs (ecmaDispatch r) a (get o (key "byteLength")) a (.ok (number 0)) ∧
      Runs (ecmaDispatch r) a (get o (key "byteOffset")) a (.ok (number 0)) ∧
      Thrown r a o err (.get k) [number 0] .typeError ∧
      Thrown r a o err (.set k) [number 0,typedValue (neutral k)] .typeError := by
  obtain ⟨run,next,props⟩ := pair.detach rfl
  have ne : err ≠ buf := by
    rintro rfl
    have live : h.objects err = some (backing r) := pair.found
    rw [live] at fresh
    contradiction
  exact ⟨_,run,props.1,props.2.1,props.2.2,
    next.invalid_access rfl (by decide : 0 < 2^53) (by rintro ⟨_,eq,_⟩; contradiction)
      ((Heap.get_other _ _ _ _ ne).trans fresh) k⟩

theorem range (pair : Pair r base h o (exampleView buf) (backing r) slots)
    (fresh : h.objects err = none) :
    Thrown r h o err (.get .u16) [number 1] .rangeError ∧
    Thrown r h o err (.set .u16) [number 1,typedValue (neutral .u16)] .rangeError :=
  pair.beyond_end rfl (by decide) ⟨4,rfl,by change 1 ≤ 4; decide,by intro k eq; cases eq; change 1 + 2 ≤ 4; decide⟩
    fresh .u16 (by change 2 < 1 + 2; decide)

theorem bad_length (data : Installed r h) (found : h.objects buf = some (backing r))
    (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (construct r.dataViewConstructor (arguments buf 3 (some 2)))
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) :=
  data.fault (final := enter h r r.dataViewConstructor) free
    (range_failure (h := enter h r r.dataViewConstructor) (b := slots)
      found rfl rfl rfl _ _ (by decide) _ (.inr ⟨2,rfl,by decide,by decide⟩))


def shared : Sharing.Payload := ⟨42,10,some 41,by decide⟩
def observedLength : Memory.Bytes := [4,0,0,0,0,0,0,0]

/-- Candidate events, without assuming an arbitrary read is allowed in
a complete shared execution. Check the address, ordering and no-tear flags. -/
theorem shared_events {c : Cell} (pair : Pair r base h o ⟨buf,1,none⟩ c shared.slots)
    (available : shared.Holds h) :
    let sc := DataBlocks.emit h [⟨.read ⟨41,0,8⟩ true true,observedLength⟩]
    let seen := DataBlocks.emit h [⟨.read ⟨41,0,8⟩ false false,observedLength⟩]
    Runs (ecmaDispatch r) h (get o (key "byteLength")) sc (.ok (number 3)) ∧
    Success r h (DataBlocks.emit seen [⟨.read ⟨42,1,2⟩ false false,[1,2]⟩]) o
      (.get .u16) [number 0,.boolean true] (number 513) ∧
    Success r h (DataBlocks.emit seen [⟨.write ⟨42,1,2⟩ .unordered false [1,2],[]⟩]) o
      (.set .u16) [number 0,number 258,.boolean false] .undefined := by
  intro sc seen
  have width : Shared.ValidLength shared observedLength := fun _ _ => rfl
  have fit : Shared.length shared (ecmaDispatch r) observedLength ≤ shared.capacity :=
    by change 4 ≤ 10; decide
  have ok : checkedViewIndex
      (Shared.observed shared (ecmaDispatch r) o ⟨buf,1,none⟩ observedLength) 0 .u16 = .ok 1 := rfl
  have write := Shared.shared_set pair available width fit (by decide : 0 < 2^53)
    (k := .u16) (num := .number (.ofInt 258)) ok false rfl
  have eq : Buffer.numericToRawBytes (ecmaDispatch r).host.agent.nan 0 .u16
      (.number (.ofInt 258)) false rfl = [1,2] := by
    change Buffer.numericToRawBytes ({} : AgentSettings).nan 0 .u16 (.number (.ofInt 258)) false rfl = _
    decide +kernel
  dsimp only [ViewElement.type] at write
  rw [show endianFlag .u16 false = false from rfl,eq] at write
  exact ⟨(Shared.properties pair available width).2.2,
    Shared.shared_get (k := .u16) pair available width fit
      (by decide : 0 < 2^53) ok true (xs := [1,2]) rfl,write⟩

end Checks.ViewConstructors
