module

public import Ecma262.Runtime.TypedFolds.Reads
public import Ecma262.Runtime.BufferConstructors.Resize
public import Ecma262.Runtime.TypedConstructorsIndices

@[expose] public section

namespace Ecma262.Runtime.TypedFolds.Resize
open WeakConstructors (Entry enter)
open BufferConstructors (localSlots filled)
open TypedConstructors (instanceCell)
open ReferenceRecords
open DataBlocks (zeros)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def slots (n : Nat) (old : List Memory.Bytes) : BufferSlots :=
  {localSlots n (some 2) with retired := old}

def cell (r : Realm) (n : Nat) (old : List Memory.Bytes) :=
  filled r.arrayBufferProto (slots n old)

def view (r : Realm) (b : ObjectId) :=
  instanceCell (r.typedProto .u8) (fixedTypedArray b .u8 0 2)

def callback (r : Realm) (fn b : ObjectId) : Cell :=
  {base := Ordinary.create (some r.functionProto),flavor := .bound fn (.object b)
    [.number (Number.ofInt 0)],callable := true}

def after (r : Realm) (h : Heap) (b : ObjectId) (n : Nat) (old : List Memory.Bytes) :=
  h.set b (cell r 0 (old ++ [zeros n]))

/-- A two-element, fixed-length Uint8Array over a resizable ArrayBuffer.
The callback is the actual resize method with the buffer and length
zero bound to it. The number of retired blocks records how often it ran. -/
structure Scene (r : Realm) (h : Heap) (a b fn cb : ObjectId) (n : Nat)
    (old : List Memory.Bytes) : Prop where
  method : Entry r h fn (.arrayBuffer .resize) (lit "resize") 1 false
  bound : h.objects cb = some (callback r fn b)
  source : h.objects a = some (view r b)
  backing : h.objects b = some (cell r n old)
  different : a ≠ b
  independent : cb ≠ b
  stable : fn ≠ b

variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {a b fn cb : ObjectId} {n i : Nat} {old : List Memory.Bytes}
local notation "dispatch" => ecmaDispatch caller opts

theorem Scene.entered (s : Scene r h a b fn cb n old) (o : ObjectId) :
    Scene r (enter h r o) a b fn cb n old :=
  ⟨s.method.after rfl,s.bound,s.source,s.backing,s.different,s.independent,s.stable⟩

theorem Scene.next (s : Scene r h a b fn cb n old) :
    Scene r (after r h b n old) a b fn cb 0 (old ++ [zeros n]) :=
  ⟨s.method.after (Heap.get_other _ _ _ _ s.stable),
   (Heap.get_other _ _ _ _ s.independent).trans s.bound,
   (Heap.get_other _ _ _ _ s.different).trans s.source,
   Heap.get_set ..,s.different,s.independent,s.stable⟩

theorem Scene.fired (s : Scene r h a b fn cb n old) (recv : Value) (args : List Value) :
    dispatchCall dispatch (.object cb) recv args h (after r h b n old) (.ok .undefined) := by
  refine .inl ⟨h,callback r fn b,⟨_,s.bound,rfl,rfl⟩,callback r fn b,
    call (.object fn) (.object b) (.number (Number.ofInt 0)::args),s.bound,rfl,?_⟩
  rw [s.method.call_iff,WeakConstructors.wrap,GlobalAudit.restored]
  refine ⟨after r (enter h r fn) b n old,BufferConstructors.exposed_ok.mpr ?_,rfl⟩
  change Runs dispatch (enter h r fn) (resizeArrayBuffer r (.object b) (.number (Number.ofInt 0))) _ _
  apply (BufferConstructors.Resize.standard_iff (h := enter h r fn) (o := b) (c := cell r n old)
    (b := slots n old) (xs := zeros n) (cap := 2) s.backing rfl rfl
    (by simp [slots,localSlots,zeros]) rfl (by decide) rfl).mpr
  rw [ite_eq_left (by exact ⟨by decide,rfl⟩)]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 90000
set_option pp.proofs false
def snap (a b : ObjectId) : TypedWitness := ⟨a,fixedTypedArray b .u8 0 2,some 2⟩

theorem Scene.validate {δ : Dispatch} (s : Scene r h a b fn cb 2 old) :
    TypedIndex.validate δ (.object a) h h (.ok (snap a b)) :=
  (TypedIndex.fixed_validate (view := fixedTypedArray b .u8 0 2) (b := slots 2 old)
    (backing := cell r 2 old) s.source rfl s.backing rfl rfl).mpr ⟨rfl,rfl⟩

theorem Scene.firstAt {δ : Dispatch} {x : Number} (s : Scene r h a b fn cb 2 old)
    (idx : typedIndex x = some i) (inside : i < 2) :
    Runs δ h (typedArrayGetElement a x) h (.ok (.number .zero)) := by
  have yes : TypedIndex.valid δ a x h h (.ok true) := by
    refine (TypedIndex.fixed_valid (view := fixedTypedArray b .u8 0 2) (b := slots 2 old)
      (backing := cell r 2 old) s.source rfl s.backing rfl rfl).mpr ⟨rfl,?_⟩
    rw [idx]
    change Except.ok true = Except.ok (decide (i < 2))
    rw [decide_eq_true inside]
  rw [←TypedIndex.run_valid] at yes
  unfold typedArrayGetElement
  apply Runs.bind_normal yes
  refine .step (.read s.source) ?_
  simp only [Program.bind,view,instanceCell]
  refine .step (.read s.backing) ?_
  simp only [Program.bind,cell,filled]
  refine .step .resolve (.step .resolve (.step .agent ?_))
  let e := Buffer.Element.u8
  change Runs δ h ((decodeElement e
    (((zeros (e.size * 2)).drop (x.intForBits.toNat * e.size)).take e.size)
    δ.host.agent.littleEndian).bind (fun v => .done (typedValue v))) _ _
  rw [((Index.typed_test x i).mp idx).2.2.2,TypedConstructors.bytes_zero inside,
    TypedConstructors.decode_zero]
  exact .done

theorem Scene.first {δ : Dispatch} (s : Scene r h a b fn cb 2 old) (inside : i < 2) :
    element δ a i h h (.ok (.number .zero)) :=
  s.firstAt ((Index.typed_index_iff _ _).mpr (Index.at_ofInt i (by omega))) inside

theorem Scene.lost {δ : Dispatch} (s : Scene r h a b fn cb 0 old) (inside : i < 2) :
    TypedJoin.Lost δ h a i :=
  (lost_at (view := fixedTypedArray b .u8 0 2) (b := slots 0 old)
    (backing := cell r 0 old) s.source rfl s.backing rfl rfl (by omega)).mpr (.inl rfl)

end Ecma262.Runtime.TypedFolds.Resize
