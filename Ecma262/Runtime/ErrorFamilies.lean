module

public import Ecma262.Runtime.ErrorFamilies.Display

@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open RealmLayout RealmStages StandardObjects
open NativeErrors (asValue)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r caller : Realm} {h f : Heap} {k : ErrorKind} {i : Nat} {o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- The common NativeError schema specializes at each of the six names,
including EvalError. Its allocation, message and cause algorithm is
independent of the name apart from prototype selection. -/
theorem native_uniform (n : NativeErrors.Kind) (r : Realm) (fn : ObjectId)
    (nt : Option ObjectId) (args : List Value) :
    intrinsic n.error = n.intrinsic ∧ prototype n.error = n.prototype ∧
    ctorParent r n.error = r.errorConstructor .base ∧
    protoParent r n.error = r.errorProto .base ∧ n.error.arity = 1 ∧
    errorConstructor r fn nt n.error args =
      NativeErrors.create r n (nt.getD fn) (argument args 0) (argument args 1) := by
  refine ⟨?_,?_,?_,?_,?_,NativeErrors.algorithm r n fn nt args⟩
  all_goals cases n <;> rfl

/-- Constructor/prototype structure and observable behavior at the exact
heap produced by the error initialization segment of CreateIntrinsics. -/
structure Certified (r : Realm) (h : Heap) (k : ErrorKind) (i : Nat) : Prop where
  cells : Installed r h k i
  properties : Properties r h k
  function : FunctionAt r h (r.errorConstructor k) ⟨k.name,none⟩ k.arity (ctorParent r k)
    true false
  protoName : ∀ caller opts host policy,
    Runs (ecmaDispatch caller opts host policy) h (errorString r (.object (r.errorProto k)))
      h (.ok (.string k.name))
  notInstance : ∀ δ, Runs δ h (isError (.object (r.errorProto k))) h (.ok false)
  distinct : ∀ l, (r.errorConstructor k = r.errorConstructor l ↔ k = l) ∧
    (r.errorProto k = r.errorProto l ↔ k = l) ∧ r.errorConstructor k ≠ r.errorProto l
  callAsNew : ∀ caller opts host policy recv args final out,
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object (r.errorConstructor k)) recv args) final out ↔
    Runs (ecmaDispatch caller opts host policy) h
      (asValue (construct (r.errorConstructor k) args)) final out
  newTarget : ∀ caller opts host policy args target final out,
    Runs (ecmaDispatch caller opts host policy) h
      (construct (r.errorConstructor k) args (some target)) final out ↔
    Runs (ecmaDispatch caller opts host policy) h
      (active r (r.errorConstructor k) k args target) final out

theorem certified (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (k : ErrorKind) :
    let r := realm p base
    Certified r (throughErrors r h i) k i := by
  intro r
  have live := installed p base h i high k
  exact ⟨live,live.properties,functionAt p base h i high k,
    fun _ _ _ _ => live.properties.prototype_string (RegExpInstances.ecma _ _ _ _),
    fun δ => (live.properties.not_instances δ).1,separate p base k,
    fun _ _ _ _ _ _ _ _ => live.properties.code.call_construct _ _,
    fun _ _ _ _ _ _ _ _ => live.properties.code.construct_iff _ _⟩

theorem stage (p : Policies) (base : Nat) (h h₁ : Heap) (i : Nat)
    (opening : Runs (stageDispatch (realm p base)) h (registerKeys (realm p base)) h₁ (.ok ()))
    (empty : ∀ o : ObjectId, base < o.id → o.id < base + 129 → h₁.objects o = none)
    (high : base + 129 ≤ i) (space : Unused h₁ i 2) :
    let r := realm p base
    Runs (stageDispatch r) h (RealmStages.stage r) (throughErrors r h₁ i) (.ok ()) ∧
    ∀ k, Certified r (throughErrors r h₁ i) k i :=
  ⟨stage_success p base h h₁ i opening empty high space,certified p base h₁ i high⟩

theorem Installed.fresh (live : Installed r h k i) (fresh : h.objects o = none) (c : Cell) :
    Installed r (h.set o c) k i := by
  have diff {id cell} (known : h.objects id = some cell) : id ≠ o := by
    intro eq
    rw [eq,fresh] at known
    contradiction
  exact ⟨(Heap.get_other _ _ _ _ (diff live.constructorAt)).trans live.constructorAt,
    (Heap.get_other _ _ _ _ (diff live.prototypeAt)).trans live.prototypeAt⟩

/-- The freshly allocated ordinary object inherits its display name and
empty message. Reading them through the prototype changes neither heap
nor the Error.isError result. -/
theorem Installed.empty_call (live : Installed r h k i) (fresh : h.objects o = none)
    (simple : k ≠ .aggregate ∧ k ≠ .suppressed) (recv : Value) :
    let δ := ecmaDispatch caller opts host policy
    let after := h.set o (errorCell (r.errorProto k))
    Runs δ h (call (.object (r.errorConstructor k)) recv) after (.ok (.object o)) ∧
    Runs δ after (isError (.object o)) after (.ok true) ∧
    Runs δ after (errorString r (.object o)) after (.ok (.string k.name)) := by
  intro δ after
  exact ⟨(live.properties.code.call_construct _ _).mpr
      (Runs.bind_normal (live.properties.empty_new fresh simple) .done),
    Instances.error_test (Heap.get_set ..),
    (live.fresh fresh _).properties.instance_string
      (RegExpInstances.ecma _ _ _ _) (Heap.get_set ..)⟩

end Ecma262.Runtime.ErrorFamilies
