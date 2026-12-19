module

public import Ecma262.Runtime.IteratorConstructors.Dispatch
public import Ecma262.Runtime.Instances

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open StandardObjects
open WeakConstructors (enter wrap Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o p nt err : ObjectId}
  {target : Option ObjectId} {args : List Value} {recv : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem intrinsic (r : Realm) :
    Intrinsic.Iterator.binding r = (lit "Iterator",r.iteratorConstructor) ∧
    Intrinsic.Iterator.globalName = some (lit "Iterator") ∧
    Intrinsic.AsyncIteratorPrototype.globalName = none ∧
    Intrinsic.IteratorHelperPrototype.globalName = none ∧
    Intrinsic.WrapForValidIteratorPrototype.globalName = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Installed.heritage (live : Installed r h) (caller : Realm) :
    Runs dispatch h (ClassDefinition.superclassParents caller (.object r.iteratorConstructor)) h
      (.ok ⟨some r.iteratorProto,r.iteratorConstructor⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := live.ctor.live
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal (live.static live.forward _) .done

theorem Installed.call_iff (live : Installed r h) :
    Runs dispatch h (call (.object r.iteratorConstructor) recv args) final out ↔
    Runs dispatch h (wrap r r.iteratorConstructor (.raise .typeError)) final out := by
  rw [live.ctor.call_iff]
  rfl

theorem Installed.reject_call (live : Installed r h) (fresh : h.objects err = none)
    (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object r.iteratorConstructor) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  live.call_iff.mpr (withContext_restores _ h ((enter h r r.iteratorConstructor).set err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh))

/-- The active function is the intrinsic of the called realm, which
can differ from the caller's realm. Omitting NewTarget defaults to it. -/
theorem Installed.construct_iff (live : Installed r h) :
    Runs dispatch h (construct r.iteratorConstructor args target) final out ↔
    Runs dispatch h (wrap r r.iteratorConstructor (iteratorConstructor r
      (some (target.getD r.iteratorConstructor)))) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := live.ctor.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Installed.reject_direct (live : Installed r h) (fresh : h.objects err = none)
    (args : List Value) (direct : target = none ∨ target = some r.iteratorConstructor) :
    Runs dispatch h (construct r.iteratorConstructor args target)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply live.construct_iff.mpr
  have same : target.getD r.iteratorConstructor = r.iteratorConstructor := by
    rcases direct with rfl|rfl <;> rfl
  simp only [same,iteratorConstructor,↓reduceIte]
  exact withContext_restores _ h ((enter h r r.iteratorConstructor).set err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Installed.derived_iff (live : Installed r h) (distinct : nt ≠ r.iteratorConstructor) :
    Runs dispatch h (construct r.iteratorConstructor args (some nt)) final (.ok o) ↔
    ∃ after proto, Runs dispatch (enter h r r.iteratorConstructor)
      (getPrototypeFromConstructor r nt Realm.iteratorProto) after (.ok proto) ∧
      after.objects o = none ∧
      final = {(after.set o (ordinaryWithSlots (some proto) [])) with contexts := h.contexts} := by
  rw [live.construct_iff]
  simp only [Option.getD_some,iteratorConstructor,distinct,↓reduceIte]
  rw [show wrap r r.iteratorConstructor = @PromiseAudit.active ObjectId r r.iteratorConstructor from rfl,
    PromiseAudit.States.active_normal]
  simp only [Instances.constructor_iff]
  constructor
  · rintro ⟨_,⟨after,p,lookup,fresh,rfl⟩,eq⟩
    exact ⟨after,p,lookup,fresh,eq⟩
  · rintro ⟨after,p,lookup,fresh,eq⟩
    exact ⟨_,⟨after,p,lookup,fresh,rfl⟩,eq⟩

theorem Installed.derived (live : Installed r h) (distinct : nt ≠ r.iteratorConstructor)
    (args : List Value)
    (getter : Runs dispatch (enter h r r.iteratorConstructor)
      (get nt (key "prototype")) mid (.ok (.object p))) (fresh : mid.objects o = none) :
    let cell := ordinaryWithSlots (some p) []
    Runs dispatch h (construct r.iteratorConstructor args (some nt))
      {(mid.set o cell) with contexts := h.contexts} (.ok o) ∧
    Instances.FreshOrdinary cell p ∧ cell.helper = none ∧ cell.wrappedIterator = none := by
  refine ⟨live.derived_iff distinct |>.mpr ⟨mid,p,?_,fresh,rfl⟩,Instances.skeleton ..,rfl,rfl⟩
  exact Runs.bind_normal getter .done

theorem Installed.fallback (live : Installed r h) (distinct : nt ≠ r.iteratorConstructor)
    (args : List Value) (nonobject : ∀ p, recv ≠ .object p)
    (getter : Runs dispatch (enter h r r.iteratorConstructor)
      (get nt (key "prototype")) mid (.ok recv))
    (owner : Runs dispatch mid (getFunctionRealm r nt) final (.ok realm))
    (fresh : final.objects o = none) :
    Runs dispatch h (construct r.iteratorConstructor args (some nt))
      {(final.set o (ordinaryWithSlots (some realm.iteratorProto) [])) with contexts := h.contexts}
      (.ok o) := by
  apply (live.derived_iff distinct).mpr
  refine ⟨final,realm.iteratorProto,?_,fresh,rfl⟩
  unfold getPrototypeFromConstructor
  apply Runs.bind_normal getter
  cases recv <;> first | exact Runs.bind_normal owner .done | exact False.elim (nonobject _ rfl)

theorem Installed.getter_throw (live : Installed r h) (distinct : nt ≠ r.iteratorConstructor)
    (args : List Value) (getter : Runs dispatch (enter h r r.iteratorConstructor)
      (get nt (key "prototype")) mid (.error (.thrown why))) :
    Runs dispatch h (construct r.iteratorConstructor args (some nt))
      {mid with contexts := h.contexts} (.error (.thrown why)) := by
  apply live.construct_iff.mpr
  simp only [Option.getD_some,iteratorConstructor,distinct,↓reduceIte]
  have run : Runs dispatch (enter h r r.iteratorConstructor)
      (ordinaryCreateFromConstructor r nt Realm.iteratorProto) mid (.error (.thrown why)) :=
    Runs.bind_abrupt (Runs.bind_abrupt getter)
  exact withContext_restores _ h mid _ _ _ (run.expose_thrown r)

end Ecma262.Runtime.IteratorConstructors
