module

public import Ecma262.Runtime.TypedCallbacks.Order
public import Ecma262.Runtime.BufferConstructors.Resize

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

namespace Shrink
open BufferConstructors
open TypedConstructors (instanceCell)
open WeakConstructors (Entry enter)
open DataBlocks (zeros)
open TypedIndex (fixed_validate fixed_valid getElement)
open Memory (Bytes)

variable {b : ObjectId} {xs : Bytes} {s : BufferSlots} {c : Cell}
  {label : JSString}

/-- A two-byte Uint8Array on a resizable buffer. Its own constructor
property is null so species construction throws when it is reached. -/
def view (r : Realm) (b : ObjectId) :=
  let c := instanceCell (r.typedProto .u8) (fixedTypedArray b .u8 0 2)
  {c with base := c.base.put (key "constructor") (DestructuringAudit.Fresh.data .null)}

def initial (r : Realm) := filled r.arrayBufferProto (localSlots 2 (some 2))

def first (h : Heap) (r : Realm) (b : ObjectId) :=
  Resize.store h b (initial r) (localSlots 2 (some 2)) (zeros 2) 0

def shorter (r : Realm) :=
  {initial r with buffer := some (Resize.updated (localSlots 2 (some 2)) (zeros 2) 0)}

def second (h : Heap) (r : Realm) (b : ObjectId) :=
  Resize.store (first h r b) b (shorter r)
    (Resize.updated (localSlots 2 (some 2)) (zeros 2) 0) [] 0

abbrev Callback (r : Realm) (h : Heap) (fn : ObjectId) (label : JSString) :=
  Entry r h fn (.arrayBuffer .resize) label 1 false

def visit (r : Realm) (o fn b : ObjectId) (mode : Mode) : Visit :=
  ⟨r,o,.object fn,.object b,mode⟩

theorem resize (cb : Callback r h fn label) (found : h.objects b = some c) (slot : c.buffer = some s)
    (bytes : s.data = some (.localBytes xs)) (size : s.byteLength = xs.length)
    (cap : s.maxByteLength = some 2) (small : v = .number .zero ∨ v = .undefined) (args : List Value) :
    Runs (ecmaDispatch r) h (call (.object fn) (.object b) (v :: args))
      (Resize.store h b c s xs 0) (.ok .undefined) := by
  apply cb.call_iff.mpr
  let inside := enter h r fn
  have actual : Runs (ecmaDispatch r) inside (resizeArrayBuffer r (.object b) v)
      (Resize.store inside b c s xs 0) (.ok .undefined) := by
    have localKind : s.isShared = false := by simp [BufferSlots.isShared,bytes]
    have current : inside.objects b = some c := found
    apply (Resize.after_receiver current slot localKind cap).mpr
    have zero : Runs (ecmaDispatch r) inside (interpret (toIndex r.options v)) inside (.ok 0) := by
      rcases small with rfl|rfl <;> exact .done
    apply Runs.bind_normal zero
    apply (Resize.checked_iff (cap := 2) (n := 0) current slot bytes size cap rfl).mpr
    rw [ite_eq_left (show 0 ≤ 2 ∧ 0 < 2^53 ∧
      (ecmaDispatch r).host.canAllocate inside 0 false = true from ⟨by decide,by decide,rfl⟩)]
    exact ⟨rfl,rfl⟩
  exact withContext_restores _ h (Resize.store inside b c s xs 0) _ _ _
    (Runs.expose_normal r actual)

theorem read_zero (typed : h.objects o = some (view r b)) (seen : h.objects b = some (initial r)) :
    Runs δ h (typedArrayGetElement o (.ofInt 0)) h (.ok (.number .zero)) := by
  have valid : Runs δ h (isValidIntegerIndex o (.ofInt 0)) h (.ok true) := by
    change run δ _ _ _ _
    rw [TypedIndex.run_valid]
    exact (fixed_valid (view := fixedTypedArray b .u8 0 2) (b := localSlots 2 (some 2))
      typed rfl seen rfl rfl).mpr ⟨rfl,rfl⟩
  unfold typedArrayGetElement
  apply Runs.bind_normal valid
  refine .step (.read typed) ?_
  simp only [Program.bind,view,instanceCell]
  refine .step (.read seen) ?_
  simp only [Program.bind,initial,filled,localSlots]
  refine .step .resolve (.step .resolve (.step .agent ?_))
  change Runs δ h (Program.bind (decodeElement .u8 (zeros Buffer.Element.u8.size) δ.host.agent.littleEndian)
    (fun a => .done (typedValue a))) _ _
  rw [TypedConstructors.decode_zero]
  exact .done

theorem read_undefined (typed : h.objects o = some (view r b))
    (seen : h.objects b = some (shorter r)) :
    Runs δ h (typedArrayGetElement o (.ofInt 1)) h (.ok .undefined) := by
  change run δ _ _ _ _
  rw [TypedIndex.run_get]
  refine .inl ⟨h,false,?_,rfl,rfl⟩
  exact (fixed_valid (view := fixedTypedArray b .u8 0 2)
    (b := Resize.updated (localSlots 2 (some 2)) (zeros 2) 0) typed rfl seen rfl rfl).mpr ⟨rfl,rfl⟩

/-- The first zero value is passed to resize. After that resize the
fixed-length view is out of bounds. A second call receives undefined,
which also converts to zero. Both calls use the installed built-in. -/
theorem visits (cb : Callback r h fn label) (typed : h.objects o = some (view r b))
    (seen : h.objects b = some (initial r)) (mode : Mode) (test : ∀ t, mode ≠ .map t) :
    let a := visit r o fn b mode
    step (ecmaDispatch r) a 0 h (first h r b) (.ok ⟨.number .zero,.undefined⟩) ∧
    step (ecmaDispatch r) a 1 (first h r b) (second h r b) (.ok ⟨.undefined,.undefined⟩) := by
  intro a
  have diff : o ≠ b := by
    rintro rfl
    have eq := Option.some.inj (typed.symm.trans seen)
    have shape := congrArg Cell.typedArray eq
    contradiction
  have separate : fn ≠ b := by
    obtain ⟨c,found,_,_,callable,_⟩ := cb.live
    rintro rfl
    have eq := Option.some.inj (found.symm.trans seen)
    rw [eq] at callable
    contradiction
  have again : Callback r (first h r b) fn label :=
    Entry.after cb (Heap.get_other _ _ _ _ separate)
  have same : (first h r b).objects o = some (view r b) :=
    (Heap.get_other _ _ _ _ diff).trans typed
  have reduced : (first h r b).objects b = some (shorter r) := Heap.get_set ..
  have no (i : Nat) : write (ecmaDispatch r) a i .undefined = success () := by
    cases mode <;> try rfl
    exact (test _ rfl).elim
  constructor
  · refine step_iff.mpr ⟨h,first h r b,read_zero typed seen,?_,?_⟩
    · exact resize (s := localSlots 2 (some 2)) (xs := zeros 2) cb seen rfl rfl rfl rfl (.inl rfl) _
    · simp only [no]
      exact ⟨rfl,rfl⟩
  · refine step_iff.mpr ⟨first h r b,second h r b,read_undefined same reduced,?_,?_⟩
    · exact resize (s := Resize.updated (localSlots 2 (some 2)) (zeros 2) 0) (xs := [])
        again reduced rfl rfl rfl rfl (.inr rfl) _
    · simp only [no]
      exact ⟨rfl,rfl⟩

def active : Operation → Prop
  | .every | .some | .forEach => True
  | _ => False

def output : Operation → Value
  | .every | .some => .boolean false
  | _ => .undefined

def endHeap (h : Heap) (r : Realm) (b : ObjectId) : Operation → Heap
  | .every => first h r b
  | _ => second h r b

theorem effectful (cb : Callback r h fn label) (typed : h.objects o = some (view r b))
    (seen : h.objects b = some (initial r)) (op : Operation) (yes : active op) :
    effect (ecmaDispatch r) r op (.object o) [.object fn,.object b]
      h (endHeap h r b op) (.ok (output op)) := by
  let w : TypedWitness := ⟨o,fixedTypedArray b .u8 0 2,some 2⟩
  have start : run (ecmaDispatch r) (validateTypedArray (.object o) .sc) h h (.ok w) := by
    rw [TypedIndex.run_validate]
    exact (fixed_validate (view := fixedTypedArray b .u8 0 2) (b := localSlots 2 (some 2))
      typed rfl seen rfl rfl).mpr ⟨rfl,rfl⟩
  refine .inl ⟨_,w,start,.inl ⟨_,_,ArrayCallbacks.callback cb,?_⟩⟩
  cases op with
  | map | filter => contradiction
  | every =>
    have first := (visits cb typed seen (.test true) (by simp)).1
    refine .inl ⟨_,.test true,⟨rfl,rfl⟩,?_⟩
    exact (Exit.decisive (n := 1) first rfl).run
  | some =>
    obtain ⟨one,two⟩ := visits cb typed seen (.test false) (by simp)
    refine .inl ⟨_,.test false,⟨rfl,rfl⟩,?_⟩
    exact (Prefix.cons one rfl (.cons two rfl .nil)).run (n := 0) (kept := []) ⟨rfl,rfl⟩
  | forEach =>
    obtain ⟨one,two⟩ := visits cb typed seen .each (by simp)
    refine .inl ⟨_,.each,⟨rfl,rfl⟩,?_⟩
    exact (Prefix.cons one rfl (.cons two rfl .nil)).run (n := 0) (kept := []) ⟨rfl,rfl⟩

theorem public_call {access : SharedAccess} (ins : TypedConstructors.Abstract r h)
    (buffers : BufferConstructors.Record r h false access)
    (typed : h.objects o = some (view r b)) (seen : h.objects b = some (initial r)) :
    ∃ cb, StandardObjects.own h r.arrayBufferProto (key "resize") =
        some (StandardObjects.Attributes.data {} (.object cb)) ∧
      ∀ op, active op →
        Runs (ecmaDispatch r) h (TypedPublic.publicCall r op.label (.object o) [.object cb,.object b])
          (endHeap h r b op) (.ok (output op)) := by
  obtain ⟨cb,label,desc,_,entry⟩ := buffers.methods (lit "resize",some 1,.resize) (by decide +kernel)
  refine ⟨cb,desc,?_⟩
  intro op yes
  obtain ⟨id,_,iff⟩ := installed (caller := r) (opts := {}) (host := {}) (policy := none)
      ins op (.object o) [.object cb,.object b]
  apply (iff _ _).mpr
  have after : Callback r (enter h r id) cb label := Entry.after entry rfl
  refine ⟨_,effectful after typed seen op yes,?_⟩
  cases op <;> rfl

end Shrink
end Ecma262.Runtime.TypedCallbacks
