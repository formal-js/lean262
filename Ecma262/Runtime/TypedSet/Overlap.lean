module

public import Ecma262.Runtime.TypedSet.Bytes

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords Memory
open DataBlocks (emit slice readEvents)
open BufferConstructors (ready Limits)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r initial : Realm} {h m base f : Heap} {src dst tmp : ObjectId}
    {start : Nat} {d s : TypedWitness} {sc dc : Cell} {sb db : BufferSlots}
    {before old rest xs : Bytes} {id cap cap' : Nat}

/-- The validations are consecutive and distinguish a pair of reads of
the byte-length slot of a growable shared buffer. -/
structure Valid (δ : Dispatch) (h base : Heap) (dst src : ObjectId) (start : Nat)
    (d s : TypedWitness) : Prop where
  checks : ∃ mid, TypedIndex.bounds δ dst h mid (.ok d) ∧ TypedIndex.bounds δ src mid base (.ok s)
  extent : s.length + start ≤ d.length
  same : s.view.element.big = d.view.element.big

theorem Valid.copied (ok : Valid δ h base dst src start d s)
    (source : base.objects s.view.buffer = some sc) (sSlot : sc.buffer = some sb)
    (target : base.objects d.view.buffer = some dc) (dSlot : dc.buffer = some db)
    (routed : route δ r d s start sb db base f out) :
    Runs δ h (TypedFn.setFromTypedArray r dst (some start) src) f out := by
  change run _ _ _ _ _
  rw [run_typed]
  obtain ⟨mid,dcheck,scheck⟩ := ok.checks
  refine .inl ⟨mid,d,dcheck,.inl ⟨base,s,scheck,
    .inl ⟨base,start,extent_iff.mpr ⟨rfl,ok.extent,rfl⟩,?_⟩⟩⟩
  rw [copyTo,ite_eq_right (fun ne => ne ok.same)]
  exact .inl ⟨base,sb,buffer_ok.mpr ⟨rfl,_,source,sSlot⟩,
    .inl ⟨base,db,buffer_ok.mpr ⟨rfl,_,target,dSlot⟩,routed⟩⟩

def staged (h : Heap) (tmp proto : ObjectId) (n : Nat) (bytes : Bytes) (events : List MemoryEntry) :=
  (emit (ready h tmp proto n none) events).set tmp (snapshotCell proto n bytes)

theorem staged_other {o p : ObjectId} {n : Nat} {ev : List MemoryEntry} (diff : o ≠ tmp) :
    (staged h tmp p n xs ev).objects o = h.objects o := by
  unfold staged
  rw [Heap.get_other _ _ _ _ diff]
  change ((h.set tmp _).set tmp _).objects o = _
  rw [Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ diff]

structure Available (δ : Dispatch) (r : Realm) (h : Heap) (tmp : ObjectId) (n : Nat) : Prop where
  prototype : Runs δ h (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto)
    h (.ok r.arrayBufferProto)
  fresh : h.objects tmp = none
  allowed : Limits δ h tmp r.arrayBufferProto n none

theorem available {access : SharedAccess} {n : Nat} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
    (installed : BufferConstructors.Record r h false access)
    (fresh : h.objects tmp = none)
    (allowed : Limits (ecmaDispatch initial opts host policy) h tmp r.arrayBufferProto n none) :
    Available (ecmaDispatch initial opts host policy) r h tmp n := by
  refine ⟨?_,fresh,allowed⟩
  exact Runs.bind_normal (installed.prototype (initial := initial) (opts := opts)
    (host := host) (policy := policy) h.contexts) .done

/-- Same physical storage requires a snapshot even if the windows
do not overlap and even if the copy has zero elements. -/
theorem Valid.cloned {block : DataBlock} {ev : List MemoryEntry}
    (ok : Valid δ h base dst src start d s)
    (source : base.objects s.view.buffer = some sc) (sSlot : sc.buffer = some sb)
    (target : base.objects d.view.buffer = some dc) (dSlot : dc.buffer = some db)
    (same : alias s.view.buffer d.view.buffer sb db = true)
    (data : sb.data = some block) (inside : s.view.byteOffset + s.byteLength ≤ block.size)
    (fresh : Available δ r base tmp s.byteLength)
    (snap : Snapshot block s.view.byteOffset s.byteLength xs ev)
    (writes : transfer δ tmp d.view.buffer 0 (typedPosition d.view start)
      s.view.element d.view.element s.length
      (staged base tmp r.arrayBufferProto s.byteLength xs ev) f out) :
    Runs δ h (TypedFn.setFromTypedArray r dst (some start) src) f out := by
  apply ok.copied source sSlot target dSlot
  rw [route,ite_eq_left same]
  exact .inl ⟨_,tmp,(clone_iff source sSlot data inside).mpr
    ⟨_,_,_,_,fresh.prototype,fresh.fresh,fresh.allowed,snap,rfl⟩,writes⟩

/-- An overlapping same-type copy reads the original source subrange.
All bytes outside the destination range are unchanged. The clone is
fresh, and no other object is modified. -/
theorem overlap_local (ok : Valid δ h base dst src start d s)
    (same : s.view.buffer = d.view.buffer) (equal : s.view.element = d.view.element)
    (shape : s.byteLength = s.length * d.view.element.size)
    (target : base.objects d.view.buffer = some dc) (slot : dc.buffer = some db)
    (data : db.data = some (.localBytes (before ++ old ++ rest)))
    (capacity : s.view.byteOffset + s.byteLength ≤ (before ++ old ++ rest).length)
    (pos : before.length = typedPosition d.view start) (len : old.length = s.byteLength)
    (fresh : Available δ r base tmp s.byteLength) :
    let payload := slice (before ++ old ++ rest) s.view.byteOffset s.byteLength
    ∃ final, Runs δ h (TypedFn.setFromTypedArray r dst (some start) src) final (.ok ()) ∧
      final.objects d.view.buffer = some (Uint8Audit.update dc db (before ++ payload ++ rest)) ∧
      (∀ j, j ≠ d.view.buffer → j ≠ tmp → final.objects j = base.objects j) ∧
      final.memoryEvents = base.memoryEvents := by
  intro payload
  have diff : d.view.buffer ≠ tmp := by
    intro eq
    rw [eq,fresh.fresh] at target
    contradiction
  have source : base.objects s.view.buffer = some dc := same ▸ target
  have size : payload.length = s.byteLength := DataBlocks.slice_length capacity
  have snap : Snapshot (.localBytes (before ++ old ++ rest)) s.view.byteOffset s.byteLength
      payload [] := ⟨size,rfl,rfl⟩
  let stage := staged base tmp r.arrayBufferProto s.byteLength payload []
  have installed : stage.objects tmp = some (snapshotCell r.arrayBufferProto s.byteLength payload) :=
    Heap.get_set ..
  have preserved : stage.objects d.view.buffer = some dc := (staged_other diff).trans target
  obtain ⟨final,copied,result,frame,events⟩ := local_bytes (δ := δ) (a := 0) (i := 0)
    (b := typedPosition d.view start) (xs := payload) (suffix := []) diff.symm
    installed rfl rfl (by simp) preserved slot data (len.trans size.symm) pos
  refine ⟨final,ok.cloned source slot target slot (alias_iff _ _ |>.mpr (.inl same))
    data capacity fresh snap ?_,result,fun j ne other => (frame j ne).trans (staged_other other),?_⟩
  · rw [transfer,ite_eq_left equal,←shape]
    rw [size] at copied
    exact copied
  · rw [events]
    change base.memoryEvents ++ [] = base.memoryEvents
    exact List.append_nil _


/-- Equal shared block IDs trigger the same path even when the two
ArrayBuffer object IDs differ. The entire list of read events is
before the first write, unlike the distinct-block case. -/
theorem overlap_shared (ok : Valid δ h base dst src start d s)
    (equal : s.view.element = d.view.element)
    (shape : s.byteLength = s.length * d.view.element.size)
    (source : base.objects s.view.buffer = some sc) (sSlot : sc.buffer = some sb)
    (target : base.objects d.view.buffer = some dc) (dSlot : dc.buffer = some db)
    (input : sb.data = some (.shared id cap))
    (output : db.data = some (.shared id cap'))
    (enough : s.view.byteOffset + s.byteLength ≤ cap)
    (room : typedPosition d.view start + s.byteLength ≤ cap')
    (fresh : Available δ r base tmp s.byteLength) (len : xs.length = s.byteLength) :
    let reads := readEvents id s.view.byteOffset (List.range s.byteLength) xs
    let writes := Uint8Audit.events Uint8Audit.writeEvent id (typedPosition d.view start) xs
    let stage := staged base tmp r.arrayBufferProto s.byteLength xs reads
    Runs δ h (TypedFn.setFromTypedArray r dst (some start) src) (emit stage writes) (.ok ()) ∧
      (emit stage writes).memoryEvents = base.memoryEvents ++ (reads ++ writes) ∧
      (∀ j, j ≠ tmp → (emit stage writes).objects j = base.objects j) := by
  intro reads writes stage
  have diff : d.view.buffer ≠ tmp := by
    intro eq
    rw [eq,fresh.fresh] at target
    contradiction
  have installed : stage.objects tmp = some (snapshotCell r.arrayBufferProto s.byteLength xs) :=
    Heap.get_set ..
  have preserved : stage.objects d.view.buffer = some dc := (staged_other diff).trans target
  have snap : Snapshot (.shared id cap) s.view.byteOffset s.byteLength xs reads := ⟨len,rfl⟩
  have same := (alias_iff (src := s.view.buffer) (dst := d.view.buffer) sb db).mpr
    (.inr ⟨id,cap,cap',input,output⟩)
  refine ⟨ok.cloned source sSlot target dSlot same input enough fresh snap ?_,
    List.append_assoc _ _ _,fun _ ne => staged_other ne⟩
  rw [transfer,ite_eq_left equal,←shape]
  have done := snapshot_writes (δ := δ) (a := 0) (i := 0) (b := typedPosition d.view start)
    (xs := xs) (suffix := []) installed rfl rfl (by simp) preserved dSlot output (by omega)
  rw [len] at done
  exact done

/-- With different shared blocks there is one unordered read immediately
followed by one unordered write for each selected byte. -/
theorem separate_shared {other : Nat} (ok : Valid δ h base dst src start d s)
    (equal : s.view.element = d.view.element)
    (source : base.objects s.view.buffer = some sc) (sSlot : sc.buffer = some sb)
    (target : base.objects d.view.buffer = some dc) (dSlot : dc.buffer = some db)
    (input : sb.data = some (.shared id cap))
    (output : db.data = some (.shared other cap'))
    (diff : id ≠ other) (separate : s.view.buffer ≠ d.view.buffer)
    (enough : s.view.byteOffset + xs.length ≤ cap)
    (room : typedPosition d.view start + xs.length ≤ cap')
    (len : xs.length = s.length * d.view.element.size) :
    Runs δ h (TypedFn.setFromTypedArray r dst (some start) src)
      (emit base (pairs id other s.view.byteOffset (typedPosition d.view start) xs)) (.ok ()) := by
  apply ok.copied source sSlot target dSlot
  have no : ¬ alias s.view.buffer d.view.buffer sb db = true := by
    rw [alias_iff]
    simp [input,output,separate,Ne.symm diff]
  simp only [route,no,transfer,equal,ite_true,←len]
  exact shared_bytes (i := 0) (a := s.view.byteOffset) (b := typedPosition d.view start) source sSlot input target dSlot output enough room

theorem clone_refused {block : DataBlock} {n : Nat}
    (source : h.objects src = some sc) (sSlot : sc.buffer = some sb)
    (data : sb.data = some block)
    (prototype : Runs δ h (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto)
      h (.ok r.arrayBufferProto))
    (fresh : h.objects tmp = none)
    (denied : ¬(n < 2^53 ∧
      δ.host.canAllocate (h.set tmp (BufferConstructors.blank r.arrayBufferProto false none)) n false = true))
    (a : Nat) :
    Runs δ h (cloneArrayBuffer r src a n)
      (h.set tmp (BufferConstructors.blank r.arrayBufferProto false none)) (.error (.fault .rangeError)) := by
  simp only [cloneArrayBuffer,Bind.bind]
  rw [BufferConstructors.read_slots source sSlot,
    show sb.detached = false by simp [BufferSlots.detached,data],ite_eq_right (by decide)]
  exact Runs.bind_abrupt (BufferConstructors.local_refused prototype fresh (by simp) denied)

end Ecma262.Runtime.TypedSet
