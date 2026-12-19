module

public import Ecma262.CollectionKeys.Combine
public import Ecma262.Runtime.TypedConstructorsInstallation
public import Ecma262.Runtime.BufferConstructors.Dispatch
public import Ecma262.Runtime.BufferConstructors.Local

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer StandardObjects
open BufferConstructors (ready localSlots filled Limits)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {h base mid : Heap} {r initial : Realm} {δ : Dispatch} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {access : SharedAccess}
    {e : Element} {o b p nt : ObjectId} {n : Nat} {c : Cell} {code : Builtin}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem data_get {k : Key} {v : Value} {writable enumerable configurable : Bool}
    (live : h.objects o = some c) (tag : c.flavor = .builtin code)
    (prop : c.base.own k = some ⟨.data v writable,enumerable,configurable⟩) :
    Runs dispatch h (get o k) mid (.ok value) ↔ mid = h ∧ value = v := by
  have outer : (dispatch).body h.contexts o c (.get k (.object o)) =
      some (ordinaryGet o k (.object o)) := by
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  have inner : (dispatch).body h.contexts o c (.own k) =
      some (.done (some ⟨.data v writable,enumerable,configurable⟩)) := by
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,prop]
  rw [get,StringInstances.invoke_iff live outer]
  constructor
  · intro run
    unfold ordinaryGet at run
    obtain ⟨_,_,seen,last⟩ := normal run
    rw [StringInstances.invoke_iff live inner] at seen
    cases seen
    cases last
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact Runs.bind_normal ((StringInstances.invoke_iff live inner).mpr .done) .done

theorem prototype {proto : ObjectId} {fallback : Realm → ObjectId}
    (live : h.objects nt = some c) (tag : c.flavor = .builtin code)
    (prop : c.base.own (key "prototype") = some (constant.data (.object proto))) :
    Runs dispatch h (getPrototypeFromConstructor r nt fallback) mid (.ok p) ↔
      mid = h ∧ p = proto := by
  unfold getPrototypeFromConstructor
  constructor
  · intro run
    obtain ⟨_,_,got,done⟩ := normal run
    obtain ⟨rfl,rfl⟩ := (data_get live tag prop).mp got
    cases done
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact Runs.bind_normal ((data_get live tag prop).mpr ⟨rfl,rfl⟩) .done

def pending (proto : ObjectId) (e : Element) (withoutLength : Bool := false) : Cell :=
  pendingView proto e withoutLength
def instanceCell (proto : ObjectId) (view : TypedArraySlots) : Cell :=
  {base := Ordinary.create (some proto), typedArray := some view}

theorem begin_iff {a : PendingTypedArray} {withoutLength : Bool} :
    Runs δ h (beginTypedArray r e nt withoutLength) mid (.ok a) ↔
    ∃ base proto, Runs δ h (getPrototypeFromConstructor r nt (fun owner => owner.typedProto e))
      base (.ok proto) ∧ base.objects a.obj = none ∧ a.element = e ∧
      mid = base.set a.obj (pending proto e withoutLength) := by
  unfold beginTypedArray
  constructor
  · intro run
    obtain ⟨_,proto,get,build⟩ := normal run
    obtain ⟨_,_,fresh,last⟩ := normal build
    cases last
    exact ⟨_,proto,get,(Instances.alloc_iff.mp fresh).1,rfl,(Instances.alloc_iff.mp fresh).2⟩
  · rcases a with ⟨id,t⟩
    rintro ⟨_,_,get,unused,rfl,rfl⟩
    exact Runs.bind_normal get (Runs.bind_normal (Instances.alloc_iff.mpr ⟨unused,rfl⟩) .done)

theorem attach_iff {view : TypedArraySlots} :
    Runs δ h (attachTypedArray o view) mid (.ok ()) ↔
    ∃ cell, h.objects o = some cell ∧ mid = h.set o (cell.attachView view) := by
  unfold attachTypedArray
  constructor
  · intro run
    obtain ⟨_,_,seen,write⟩ := normal run
    obtain ⟨cell,live,rfl,eq⟩ := EnvironmentRecords.issued seen
    cases eq
    change ReferenceRecords.run _ (Runtime.write _ _) _ _ _ at write
    rw [ReferenceRecords.run_write] at write
    obtain ⟨_,eq,_⟩ := write
    exact ⟨_,live,eq⟩
  · rintro ⟨cell,live,rfl⟩
    exact .step (.read live) (.step (.write live) .done)

def staged (h : Heap) (r : Realm) (e : Element) (o : ObjectId) :=
  h.set o (pending (r.typedProto e) e)

def finished (h : Heap) (r : Realm) (e : Element) (o b : ObjectId) (n : Nat) :=
  (ready (staged h r e o) b r.arrayBufferProto (e.size * n) none).set o
    (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n))

theorem finished_view (h : Heap) (r : Realm) (e : Element) (o b : ObjectId) (n : Nat) :
    (finished h r e o b n).objects o =
      some (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n)) := Heap.get_set ..

theorem finished_buffer (h : Heap) (r : Realm) (e : Element) (o b : ObjectId) (n : Nat)
    (ne : o ≠ b) :
    (finished h r e o b n).objects b =
      some (filled r.arrayBufferProto (localSlots (e.size * n) none)) := by
  rw [finished,Heap.get_other _ _ _ _ ne.symm,BufferConstructors.ready_at]

theorem proto_buffer (normal : BufferConstructors.Record r h false access)
    (same : base.objects r.arrayBufferConstructor = h.objects r.arrayBufferConstructor) :
    Runs dispatch base
      (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto) mid (.ok p) ↔
    mid = base ∧ p = r.arrayBufferProto := by
  obtain ⟨cell,live,_,tag,_⟩ := normal.constructor.live
  have prop := normal.forward
  simp only [own,live,Option.bind_some] at prop
  exact prototype (same.trans live) tag prop

theorem Record.proto (typed : Record r h e) (same : base.objects = h.objects) :
    Runs dispatch base
      (getPrototypeFromConstructor r (r.typedConstructor e) (fun q => q.typedProto e)) mid (.ok p) ↔
    mid = base ∧ p = r.typedProto e := by
  obtain ⟨cell,live,_,tag,_⟩ := typed.constructor
  have prop := typed.forward
  simp only [own,live,Option.bind_some] at prop
  exact prototype (by rw [same,live]) tag prop

theorem untouched (normal : BufferConstructors.Record r h false access)
    (same : base.objects = h.objects) (fresh : base.objects o = none) :
    (staged base r e o).objects r.arrayBufferConstructor = h.objects r.arrayBufferConstructor := by
  have ne : r.arrayBufferConstructor ≠ o := by
    intro eq
    obtain ⟨_,live,_⟩ := normal.constructor.live
    change h.objects r.arrayBufferConstructor = some _ at live
    rw [← eq,same,live] at fresh
    contradiction
  rw [staged,Heap.get_other _ _ _ _ ne,same]

theorem diff (unused : (staged base r e o).objects b = none) : o ≠ b := by
  rintro rfl
  rw [staged,Heap.get_set] at unused
  contradiction

private theorem uncaptured (n : Nat) (ne : o ≠ b) :
    (ready (staged base r e o) b r.arrayBufferProto (e.size * n) none).objects o =
      some (pending (r.typedProto e) e) := by
  simp only [ready,Option.isSome_none,Bool.false_eq_true,ite_false,BufferConstructors.staged,
    Heap.get_other _ _ _ _ ne,staged,Heap.get_set]

/-- Exact fresh allocations and the host's byte reservation decision.
The two separate prototype reads are proved from the installed data
properties. A different calling context stack is permitted. -/
theorem Record.allocate_iff (typed : Record r h e)
    (ordinary : BufferConstructors.Record r h false access) (same : base.objects = h.objects) :
    Runs dispatch base (allocateTypedArray r e (r.typedConstructor e) n) mid (.ok o) ↔
    base.objects o = none ∧ ∃ b, (staged base r e o).objects b = none ∧
      Limits dispatch (staged base r e o) b r.arrayBufferProto (e.size * n) none ∧
      mid = finished base r e o b n := by
  unfold allocateTypedArray
  constructor
  · intro run
    obtain ⟨after,a,beginRun,tail⟩ := normal run
    obtain ⟨_,_,get,fresh,el,rfl⟩ := begin_iff.mp beginRun
    obtain ⟨rfl,rfl⟩ := (typed.proto same).mp get
    obtain ⟨_,⟨⟩,make,last⟩ := normal tail
    cases last
    unfold allocateTypedArrayBuffer at make
    obtain ⟨_,b,allocate,attach⟩ := normal make
    obtain ⟨_,_,lookup,unused,room,rfl⟩ := BufferConstructors.local_iff.mp allocate
    obtain ⟨rfl,rfl⟩ := (proto_buffer ordinary (untouched ordinary same fresh)).mp lookup
    rw [el] at attach room
    obtain ⟨_,live,rfl⟩ := attach_iff.mp attach
    have eq := (uncaptured n (diff unused)).symm.trans live
    cases eq
    exact ⟨fresh,b,unused,room,rfl⟩
  · rintro ⟨fresh,b,unused,room,rfl⟩
    have beginRun : Runs dispatch base (beginTypedArray r e (r.typedConstructor e))
        (staged base r e o) (.ok ⟨o,e⟩) :=
      (begin_iff (withoutLength := false)).mpr ⟨_,_,(typed.proto same).mpr ⟨rfl,rfl⟩,fresh,rfl,rfl⟩
    have get := (proto_buffer (initial := initial) (opts := opts) (host := host) (policy := policy)
      ordinary (untouched (e := e) ordinary same fresh)).mpr ⟨rfl,rfl⟩
    have alloc := BufferConstructors.local_success get unused room
    apply Runs.bind_normal beginRun
    apply Runs.bind_normal (h' := finished base r e o b n) (a := ())
    · exact Runs.bind_normal alloc (attach_iff.mpr ⟨_,uncaptured n (diff unused),rfl⟩)
    · exact .done

theorem Record.allocated (typed : Record r h e)
    (ordinary : BufferConstructors.Record r h false access)
    (run : Runs dispatch h (allocateTypedArray r e (r.typedConstructor e) n) mid (.ok o)) :
    ∃ c view backing b, mid.objects o = some c ∧ c.typedArray = some view ∧
      mid.objects view.buffer = some backing ∧ backing.buffer = some b ∧
      o ≠ view.buffer ∧ view.element = e ∧ view.byteOffset = 0 ∧
      view.arrayLength = some n ∧ b.byteLength = e.size * n := by
  obtain ⟨_,b,unused,_,rfl⟩ := (typed.allocate_iff ordinary rfl).mp run
  exact ⟨_,_,_,_,finished_view ..,rfl,finished_buffer h r e o b n (diff unused),
    rfl,diff unused,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.TypedConstructors
