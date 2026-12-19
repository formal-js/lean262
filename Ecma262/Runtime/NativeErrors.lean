module

public import Ecma262.Runtime.NativeErrors.Dispatch
public import Ecma262.Runtime.Instances

@[expose] public section

namespace Ecma262.Runtime.NativeErrors
open RealmStages RealmLayout

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r caller : Realm} {h final : Heap} {k : Kind} {o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {sort : Option Sort.Policy}

/-- The specialization to the six native error constructors. NewTarget
selects both the observable prototype lookup and the fallback realm.
The message conversion and cause check follow allocation in that order. -/
def create (r : Realm) (k : Kind) (target : ObjectId) (message options : Value) :
    Program ObjectId := do
  let proto ← getPrototypeFromConstructor r target (fun owner => owner.errorProto k.error)
  let obj ← alloc (errorCell proto)
  if message ≠ .undefined then
    let text ← interpret (toJSString r.options message)
    createNonEnumerableDataPropertyOrThrow obj (key "message") (.string text)
  installErrorCause obj options
  return obj

theorem algorithm (r : Realm) (k : Kind) (fn : ObjectId) (nt : Option ObjectId) (args : List Value) :
    errorConstructor r fn nt k.error args =
      create r k (nt.getD fn) (argument args 0) (argument args 1) := by
  cases k <;> rfl

def instanceCell (r : Realm) (k : Kind) := errorCell (k.prototype.get r)

theorem Installed.prototype_lookup (live : Installed r h k) :
    Runs (ecmaDispatch caller opts host sort) h
      (getPrototypeFromConstructor r (k.intrinsic.get r) (fun owner => owner.errorProto k.error))
      h (.ok (k.prototype.get r)) := by
  let fn := k.intrinsic.get r
  refine .step (response := .ok (.object (k.prototype.get r))) (h' := h)
    (.invoke live.ctor (body := ordinaryGet fn (key "prototype") (.object fn)) rfl ?_) .done
  refine .step (.invoke live.ctor (body := .done ((linkedCtor r k.error).base.own (key "prototype")))
    rfl .done) ?_
  cases k <;> exact .done

/-- The complete zero-argument constructor run starts in an arbitrary
calling realm with an arbitrary context stack and restores that stack. -/
theorem Installed.construct_empty (live : Installed r h k) (fresh : h.objects o = none) :
    Runs (ecmaDispatch caller opts host sort) h (construct (k.intrinsic.get r))
      (h.set o (instanceCell r k)) (.ok o) := by
  let fn := k.intrinsic.get r
  let ctx : ExecutionContext := {realm := r,function := some fn}
  let inside := {h with contexts := ctx :: h.contexts}
  let δ := ecmaDispatch caller opts host sort
  have here : Installed r inside k := ⟨live.ctor,live.proto⟩
  have run : Runs δ inside (errorConstructor r fn (some fn) k.error [])
      (inside.set o (instanceCell r k)) (.ok o) := by
    rw [algorithm]
    apply Runs.bind_normal here.prototype_lookup
    exact .step (.alloc fresh) .done
  exact (live.construct_iff [] fn).mpr
    (withContext_restores δ h _ ctx _ _ (Runs.expose_normal r run))

theorem Installed.call_empty (live : Installed r h k) (fresh : h.objects o = none)
    (recv : Value) :
    Runs (ecmaDispatch caller opts host sort) h (call (.object (k.intrinsic.get r)) recv)
      (h.set o (instanceCell r k)) (.ok (.object o)) :=
  (live.call_construct recv []).mpr (Runs.bind_normal (live.construct_empty fresh) .done)

theorem is_instance (δ : Dispatch) (h : Heap) (o : ObjectId) (r : Realm) (k : Kind) :
    let c := instanceCell r k
    c.flavor = .ordinary ∧ c.base.prototype = some (r.errorProto k.error) ∧
    c.base.own (key "message") = none ∧ c.base.own (key "cause") = none ∧
      Runs δ (h.set o c) (isError (.object o)) (h.set o c) (.ok true) := by
  intro c
  obtain ⟨shape,_,_,test⟩ := Instances.error_instance (k.prototype.get r) o δ h
  exact ⟨shape.1,shape.2.1.trans (congrArg some (k.proto r)),
    shape.2.2.2.1 _,shape.2.2.2.1 _,test⟩

theorem Installed.not_instance (live : Installed r h k) (δ : Dispatch) :
    Runs δ h (isError (.object (k.prototype.get r))) h (.ok false) :=
  Instances.error_test live.proto

/-- The implementation's five implicit faults use the corresponding
intrinsic prototype without consulting replaceable global bindings. -/
theorem expose_fault (r : Realm) {δ : Dispatch} {p : Program α} {f : Fault}
    (run : Runs δ h p final (.error (.fault f))) (fresh : final.objects o = none) :
    Runs δ h (exposeThrow r p) (final.set o (instanceCell r (Kind.fault f)))
      (.error (.thrown (.object o))) := by
  unfold instanceCell
  rw [Kind.proto,Kind.of_fault]
  exact Runs.expose_fault r run fresh

theorem no_implicit_eval (p : Policies) (base : Nat) (f : Fault) :
    let r := realm p base
    r.errorProto (.native f) ≠ Kind.eval.prototype.get r := by
  intro r
  rw [←Kind.of_fault f,Kind.proto]
  intro eq
  have same := (Kind.identities p base (Kind.fault f) .eval).2.1.mp eq
  exact ((Kind.fault f).fault_iff.mp ⟨f,Kind.of_fault f⟩) same

open StandardObjects

/-- The first heap is the end of CreateIntrinsics, the second the end
of SetDefaultGlobalBindings. The identifier in the initialized global,
the intrinsic identity, and both directions of the prototype link agree. -/
structure Resolved (r : Realm) (intrinsics globals : Heap) (k : Kind) : Prop where
  identity : k.intrinsic.get r = r.errorConstructor k.error
  global : own globals r.globalObject (.str k.error.name) =
    some (Attributes.data {} (.object (k.intrinsic.get r)))
  function : FunctionAt r intrinsics (k.intrinsic.get r) ⟨k.error.name,none⟩ 1
    (Intrinsic.Error.get r) true false
  prototype : pointsTo intrinsics (k.intrinsic.get r) (key "prototype") (r.errorProto k.error)
  back : pointsTo intrinsics (r.errorProto k.error) (key "constructor") (k.intrinsic.get r)

theorem resolve {before intrinsics globals : Heap} {thisValue : ObjectId}
    {options : StandardObjects.Options}
    (post : InitialState r before intrinsics globals thisValue options) (k : Kind) :
    Resolved r intrinsics globals k := by
  have member : k.intrinsic ∈ Constructors := List.mem_append_left _ (k.exposed .concurrent)
  have fn := post.functions.1 k.intrinsic member
  rw [k.binding,(k.attributes r).2.1,(k.attributes r).2.2.2] at fn
  have pair : (k.intrinsic.get r,r.errorProto k.error) ∈ prototypePairs r := by
    rw [k.constructor]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k.error,k.installed,rfl⟩)
  obtain ⟨forward,back⟩ := post.prototypes.2.1 _ pair
  refine ⟨k.constructor r,k.property post.globalBindings,fn,forward,back ?_ (.inl ?_)⟩
  · intro eq
    have impossible := post.intrinsicIds.1 k.intrinsic .Iterator eq
    cases k <;> contradiction
  · intro eq
    have impossible := post.intrinsicIds.1 k.intrinsic .WeakRef eq
    cases k <;> contradiction

end Ecma262.Runtime.NativeErrors
