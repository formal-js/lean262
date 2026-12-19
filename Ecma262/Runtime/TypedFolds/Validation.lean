module

public import Ecma262.Runtime.TypedFolds.Reads

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedFolds
open ArrayFolds (Operation miss select)
open TypedPublic (publicCall)
open TypedConstructors (Abstract)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h : Heap} {o cb err : ObjectId} {c backing fn : Cell}
  {view : TypedArraySlots} {b : BufferSlots}
local notation "dispatch" => ecmaDispatch caller opts host policy

def typeFailure (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

private theorem publish (ins : Abstract r h) (fresh : h.objects err = none)
    (op : Operation) (recv : Value) (args : List Value)
    (fail : ∀ f, effect dispatch r op recv args (enter h r f) (enter h r f)
      (.error (.fault .typeError))) :
    Runs dispatch h (publicCall r op.label recv args) (typeFailure r h err)
      (.error (.thrown (.object err))) := by
  obtain ⟨f,_,link⟩ := installed (caller := caller) (opts := opts) (host := host) (policy := policy)
    ins op recv args
  exact (link _ _).mpr ⟨_,typeFailure r (enter h r f) err,_,fail f,⟨err,fresh,rfl,rfl⟩,rfl⟩

/-- An invalid view at entry (including detachment) raises a fresh TypeError
before testing the callback. Contrast a later invalidation, which merely
produces undefined at the affected indices. -/
theorem invalid_at_entry (ins : Abstract r h) (fresh : h.objects err = none)
    (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (localRead : b.growable = false)
    (bad : (TypedWitness.mk o view (if b.detached then none else some b.byteLength)).outOfBounds
      = true) (op : Operation) (args : List Value) :
    Runs dispatch h (publicCall r op.label (.object o) args) (typeFailure r h err)
      (.error (.thrown (.object err))) := by
  apply publish ins fresh op _ args
  intro f
  refine abrupt_iff.mpr (.inl ?_)
  exact (TypedIndex.fixed_validate (h := enter h r f) (o := o) found typed seen slot localRead).mpr
    ⟨rfl,(ite_eq_left bad).symm⟩

/-- The callback check still precedes any empty-list early return. -/
theorem missing_callback (ins : Abstract r h) (fresh : h.objects err = none)
    (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (localRead : b.growable = false) (op : Operation) :
    Runs dispatch h (publicCall r op.label (.object o) []) (typeFailure r h err)
      (.error (.thrown (.object err))) := by
  apply publish ins fresh op _ []
  intro f
  apply abrupt_iff.mpr
  let w := TypedWitness.mk o view (if b.detached then none else some b.byteLength)
  by_cases bad : w.outOfBounds = true
  · exact .inl ((TypedIndex.fixed_validate (h := enter h r f) (o := o) found typed seen slot
      localRead).mpr ⟨rfl,(ite_eq_left bad).symm⟩)
  refine .inr ⟨w,_,(TypedIndex.fixed_validate (h := enter h r f) (o := o) found typed seen slot
    localRead).mpr ⟨rfl,(ite_eq_right bad).symm⟩,.inl ⟨rfl,rfl,?_⟩⟩
  intro cb eq
  contradiction

/-- A length-zero reduction distinguishes missing from explicit undefined.
The initializer is returned unchanged without a callback invocation. -/
theorem empty_reduce (ins : Abstract r h) (fresh : h.objects err = none)
    (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (localRead : b.growable = false)
    (fits : (TypedWitness.mk o view (if b.detached then none else some b.byteLength)).outOfBounds
      = false)
    (empty : (TypedWitness.mk o view (if b.detached then none else some b.byteLength)).length = 0)
    (present : h.objects cb = some fn) (callable : fn.callable = true)
    (d : Bool) (seed : Value) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb])
      (typeFailure r h err) (.error (.thrown (.object err))) ∧
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb,seed])
      h (.ok seed) := by
  let w := TypedWitness.mk o view (if b.detached then none else some b.byteLength)
  have ok (f : ObjectId) : TypedIndex.validate dispatch (.object o) (enter h r f) (enter h r f)
      (.ok w) := (TypedIndex.fixed_validate (h := enter h r f) (o := o) found typed seen slot
    localRead).mpr ⟨rfl,(ite_eq_right (Bool.eq_false_iff.mp fits)).symm⟩
  have noIndices : ArrayFolds.indices d w.length = [] := by
    change w.length = 0 at empty
    rw [empty]
    cases d <;> rfl
  constructor
  · apply publish ins fresh (.reduce d) _ _
    intro f
    refine abrupt_iff.mpr (.inr ⟨_,_,ok f,.inr ⟨cb,fn,rfl,present,callable,?_⟩⟩)
    rw [body,noIndices]
    exact ⟨rfl,rfl⟩
  obtain ⟨f,_,link⟩ := installed (caller := caller) (opts := opts) (host := host) (policy := policy)
    ins (.reduce d) (.object o) [.object cb,seed]
  refine (link _ _).mpr ⟨enter h r f,success_iff.mpr ⟨_,_,cb,fn,ok f,rfl,present,callable,?_⟩,rfl⟩
  rw [body,noIndices]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.TypedFolds
