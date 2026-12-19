import Ecma262.Runtime.BufferResize

namespace Ecma262.Runtime.BufferResize.Checks
open BufferPublic (publicCall)
open BufferConstructors (Record)
open WeakConstructors (enter)
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o t err : ObjectId} {access : SharedAccess}

def slots (xs : Bytes) (retired : List Bytes := []) : BufferSlots :=
  {data := some (.localBytes xs),byteLength := xs.length,maxByteLength := some 4,retired := retired}
def cell (xs : Bytes) (retired : List Bytes := []) : Cell :=
  {base := Ordinary.create none,buffer := some (slots xs retired)}

def request (r : Realm) (o : ObjectId) :=
  publicCall r false (lit "resize") (.object o) [.number (Number.ofInt 3)]

/-- A host can modify data without detaching, then decline to handle
the resize. The default path must copy the bytes at this point. -/
def host (allow : Bool) : Host where
  canAllocate := fun _ _ _ => allow
  resizeBuffer := fun obj _ => do
    setBufferSlots obj (slots [88])
    return false

theorem permitted (δ : Dispatch) (seen : h.objects o = some (cell [77])) :
    Passed δ r (.object o) (.number (Number.ofInt 3)) h h o 3 := by
  have present : available h o (slots [77]) := available_iff.mpr ⟨_,seen,rfl⟩
  refine ⟨⟨rfl,_,4,present,rfl,rfl⟩,?_,_,4,present,rfl,rfl,by decide⟩
  rw [←BigIntAudit.Width.index_steps]
  exact .done

theorem decline (allow : Bool) (seen : h.objects o = some (cell [77])) :
    hook (ecmaDispatch r {} (host allow)) o 3 h (h.set o (cell [88])) (.ok false) := by
  refine ⟨.step (.read seen) (.step (.write seen) .done),True.intro,?_,slots [88],
    available_iff.mpr ⟨_,Heap.get_set ..,rfl⟩,rfl,by simp⟩
  simp [Heap.set,cell,slots,BufferSlots.detached]

theorem copied_after_hook (ins : Record r h false access)
    (seen : h.objects o = some (cell [77])) :
    Runs (ecmaDispatch r {} (host true)) h (request r o)
      ((h.set o (cell [88])).set o (cell [88,0,0] [[88]])) (.ok .undefined) := by
  obtain ⟨fn,_,link⟩ := installed (caller := r) (opts := {}) (host := host true) (policy := none)
    ins (.object o) [.number (Number.ofInt 3)]
  have found : (enter h r fn).objects o = some (cell [77]) := seen
  have yes := unhandled (r := r) (b := slots [88]) (xs := [88])
    (permitted _ found) (decline (r := r) true found) (Heap.get_set ..) rfl rfl rfl
  exact (link _ _).mpr ⟨_,yes,rfl⟩

theorem allocation_denied (ins : Record r h false access)
    (seen : h.objects o = some (cell [77])) (fresh : h.objects err = none) :
    Runs (ecmaDispatch r {} (host false)) h (request r o)
      ((h.set o (cell [88])).set err (errorCell (r.errorProto (.native .rangeError))))
      (.error (.thrown (.object err))) := by
  obtain ⟨fn,_,link⟩ := installed (caller := r) (opts := {}) (host := host false) (policy := none)
    ins (.object o) [.number (Number.ofInt 3)]
  have found : (enter h r fn).objects o = some (cell [77]) := seen
  have no := unhandled (r := r) (b := slots [88]) (xs := [88])
    (permitted _ found) (decline (r := r) false found) (Heap.get_set ..) rfl rfl rfl
  have ne : err ≠ o := by intro eq; subst err; rw [seen] at fresh; contradiction
  let mid := (enter h r fn).set o (cell [88])
  have free : mid.objects err = none := (Heap.get_other _ _ _ _ ne).trans fresh
  exact (link _ _).mpr ⟨mid,mid.set err (errorCell (r.errorProto (.native .rangeError))),
    _,no,⟨err,free,rfl,rfl⟩,rfl⟩

def direct : Host where
  canAllocate := fun _ _ _ => false
  resizeBuffer := fun obj n => do
    unless n = 3 do return false
    setBufferSlots obj (slots [77,0,0])
    return true

theorem no_fallback (ins : Record r h false access) (seen : h.objects o = some (cell [77])) :
    Runs (ecmaDispatch r {} direct) h (request r o)
      (h.set o (cell [77,0,0])) (.ok .undefined) := by
  obtain ⟨fn,_,link⟩ := installed (caller := r) (opts := {}) (host := direct) (policy := none)
    ins (.object o) [.number (Number.ofInt 3)]
  let start := enter h r fn
  have found : start.objects o = some (cell [77]) := seen
  have done : hook (ecmaDispatch r {} direct) o 3 start (start.set o (cell [77,0,0])) (.ok true) := by
    refine ⟨.step (.read found) (.step (.write found) .done),True.intro,?_,slots [77,0,0],
      available_iff.mpr ⟨_,Heap.get_set ..,rfl⟩,rfl,fun _ => rfl⟩
    simp [Heap.set,cell,slots,BufferSlots.detached]
  exact (link _ _).mpr ⟨_,(handled (r := r) (permitted _ found) done).1,rfl⟩

def throwing (why : Value) : Host where
  resizeBuffer := fun _ _ => .fail (.thrown why)

theorem propagate (ins : Record r h false access) (seen : h.objects o = some (cell [77]))
    (why : Value) :
    Runs (ecmaDispatch r {} (throwing why)) h (request r o) h (.error (.thrown why)) := by
  obtain ⟨fn,_,link⟩ := installed (caller := r) (opts := {}) (host := throwing why) (policy := none)
    ins (.object o) [.number (Number.ofInt 3)]
  let start := enter h r fn
  have found : start.objects o = some (cell [77]) := seen
  have bad : hook (ecmaDispatch r {} (throwing why)) o 3 start start (.error (.thrown why)) :=
    ⟨.done,True.intro,rfl,slots [77],available_iff.mpr ⟨_,found,rfl⟩,rfl,by simp⟩
  exact (link _ _).mpr ⟨start,start,_,(threw (r := r) (permitted _ found) bad).1,⟨rfl,rfl⟩,rfl⟩

/-- The thrown error is allocated only after the length argument has
successfully transferred the source. Neither object is rolled back. -/
theorem transfer_before_range (ins : Record r h false access)
    (fresh : h.objects o = none) (free : h.objects t = none) (unused : h.objects err = none)
    (toNe : t ≠ o) (eo : err ≠ o) (et : err ≠ t) :
    ∃ fn see last, let start := h.set o (Transfer.receiver fn see)
      Runs (ecmaDispatch r) start (publicCall r false (lit "resize") (.object o) [.object o])
        last (.error (.thrown (.object err))) ∧
      last.objects o = some (Transfer.empty fn see) ∧
      last.objects t = some (BufferConstructors.filled r.arrayBufferProto
        (BufferTransfer.destination [] 0 (some 0))) ∧
      last.objects err = some (errorCell (r.errorProto (.native .typeError))) := by
  obtain ⟨fn,see,actual⟩ := Transfer.scenario ins fresh free unused toNe eo et
  exact ⟨fn,see,_,actual,(Heap.get_other _ _ _ _ eo.symm).trans Transfer.moved_at,
    (Heap.get_other _ _ _ _ et.symm).trans
      ((Heap.get_other _ _ _ _ toNe).trans (Heap.get_set ..)),Heap.get_set ..⟩

end Ecma262.Runtime.BufferResize.Checks
