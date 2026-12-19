module

public import Ecma262.Runtime.PromiseAudit.Capability

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords
open ArgumentAudit (expectObject run_object_required)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r caller : Realm} {h f : Heap} {o sub defaultCtor : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {i : Nat}

def species (δ : Dispatch) (r : Realm) (o fallback : ObjectId) : Effect ObjectId :=
  followed (method δ o (.get (key "constructor") (.object o))) fun ctor =>
  if ctor = .undefined then success fallback else
    followed (expectObject ctor) fun fn =>
    followed (method δ fn (.get (.sym r.speciesSymbol) (.object fn))) fun selected =>
    if selected = .undefined ∨ selected = .null then success fallback else
      followed (slot Cell.constructor selected) fun ok =>
      if ok then expectObject selected else ReferenceRecords.failure .typeError

theorem run_species :
    run δ (speciesConstructor r o defaultCtor) = species δ r o defaultCtor := by
  simp only [speciesConstructor,species,Runtime.get,Bind.bind,pure,run_bind,run_invoke,
    run_if,run_done,run_object_required,run_constructor,run_raise]

theorem Installed.getter_run (live : Installed r h i) (recv : Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (invoke r.promiseConstructor (.get (.sym r.speciesSymbol) recv)) h (.ok recv) := by
  let k := Key.sym r.speciesSymbol
  let δ := ecmaDispatch caller opts host policy
  have found : (linked r i).base.own k = some ⟨.accessor (some ⟨i+8⟩) none,false,true⟩ := by
    simp only [k,linked,RealmStages.accessorCell,Ordinary.put,ite_true]
  have own : Runs δ h (invoke r.promiseConstructor (.own k)) h
      (.ok (some ⟨.accessor (some ⟨i+8⟩) none,false,true⟩)) := by
    rw [←found]
    exact .step (.invoke live.ctor (body := .done ((linked r i).base.own k)) rfl .done) .done
  refine .step (.invoke live.ctor (body := ordinaryGet r.promiseConstructor k recv) rfl ?_) .done
  unfold ordinaryGet
  exact Runs.bind_normal own (live.properties.speciesAt.species recv [])

theorem Installed.default_constructor (live : Installed r h i)
    (cell : h.objects o = some (initial r.promiseProto)) :
    Runs (ecmaDispatch caller opts host policy) h (get o (key "constructor")) h
      (.ok (.object r.promiseConstructor)) := by
  let k := key "constructor"
  refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
  refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object o)) rfl ?_) .done
  exact .step (.invoke live.proto (body := .done ((inherited r i).base.own k)) rfl .done) .done

theorem selected {ctor result : ObjectId} {mid : Heap}
    (first : Runs δ h (get o (key "constructor")) mid (.ok (.object ctor)))
    (next : Runs δ mid (get ctor (.sym r.speciesSymbol)) f (.ok (.object result)))
    (valid : Has f Cell.constructor result) :
    Runs δ h (speciesConstructor r o defaultCtor) f (.ok result) := by
  change run _ _ _ _ _
  rw [run_species,species]
  refine .inl ⟨_,_,Conventions.method_iff.mp first,?_⟩
  simp only [reduceCtorEq,ite_false,expectObject,followed_success]
  refine .inl ⟨_,_,Conventions.method_iff.mp next,?_⟩
  simp only [reduceCtorEq,or_self,ite_false]
  exact .inl ⟨_,true,positive.mpr ⟨rfl,_,rfl,valid⟩,rfl,rfl⟩

theorem Installed.default_species (live : Installed r h i)
    (cell : h.objects o = some (initial r.promiseProto)) :
    Runs (ecmaDispatch caller opts host policy) h (speciesConstructor r o defaultCtor) h
      (.ok r.promiseConstructor) :=
  selected (live.default_constructor cell) (live.getter_run _) ⟨_,live.ctor,rfl⟩

/-- The inherited accessor receives the subclass constructor, even though
the defining object is the original intrinsic. The selected constructor
is used after the observable constructor and species reads. -/
theorem Installed.subclass_species (live : Installed r f i) {c : Cell} {slots : FunctionSlots}
    (first : Runs (ecmaDispatch caller opts host policy) h (get o (key "constructor")) f
      (.ok (.object sub)))
    (present : f.objects sub = some c) (fn : c.flavor = .function slots)
    (parent : c.base.prototype = some r.promiseConstructor)
    (none : c.base.own (.sym r.speciesSymbol) = Option.none) (make : c.constructor = true) :
    Runs (ecmaDispatch caller opts host policy) h (speciesConstructor r o defaultCtor) f
      (.ok sub) := by
  let k := Key.sym r.speciesSymbol
  let δ := ecmaDispatch caller opts host policy
  apply selected first _ ⟨_,present,make⟩
  have firstBody : δ.body f.contexts sub c (.get k (.object sub)) =
      some (ordinaryGet sub k (.object sub)) := by simp [δ,ecmaDispatch,fn,functionBody,ordinaryBody]
  have own : δ.body f.contexts sub c (.own k) = some (.done Option.none) := by
    simp [δ,k,ecmaDispatch,fn,functionBody,ordinaryBody,none]
  have base : δ.body f.contexts sub c .getProto = some (.done (some r.promiseConstructor)) := by
    simp [δ,ecmaDispatch,fn,functionBody,ordinaryBody,parent]
  refine .step (.invoke present firstBody ?_) .done
  refine .step (.invoke present own .done) (.step (.invoke present base .done) ?_)
  exact live.getter_run (.object sub)

theorem missing_species {id : ObjectId} {mid : Heap} {v : Value}
    (first : Runs δ h (get o (key "constructor")) mid (.ok (.object id)))
    (next : Runs δ mid (get id (.sym r.speciesSymbol)) f (.ok v))
    (empty : v = .undefined ∨ v = .null) :
    Runs δ h (speciesConstructor r o defaultCtor) f (.ok defaultCtor) := by
  change run _ _ _ _ _
  rw [run_species,species]
  refine .inl ⟨_,_,Conventions.method_iff.mp first,?_⟩
  simp only [reduceCtorEq,ite_false,expectObject,followed_success]
  refine .inl ⟨_,_,Conventions.method_iff.mp next,?_⟩
  simp only [ite_eq_left empty]
  exact ⟨rfl,rfl⟩

theorem run_then (recv fulfilled rejected : Value) :
    run δ (PromiseFn.thenDo r recv fulfilled rejected) =
      followed (slot Cell.hasPromiseState recv) fun ok =>
      if ok then
        followed (expectObject recv) fun obj =>
        followed (species δ r obj r.promiseConstructor) fun ctor =>
        followed (capability δ r (.object ctor)) fun cap =>
        run δ (performPromiseThen r obj fulfilled rejected (some cap))
      else ReferenceRecords.failure .typeError := by
  simp only [PromiseFn.thenDo,Bind.bind,run_bind,run_if,run_raise,brand,run_object_required,
    run_species,run_capability]

theorem run_finally (recv callback : Value) :
    run δ (PromiseFn.finallyDo r recv callback) =
      followed (expectObject recv) fun obj =>
      followed (species δ r obj r.promiseConstructor) fun ctor =>
      followed (slot Cell.callable callback) fun valid =>
      if valid then
        followed (expectObject callback) fun fn =>
        followed (run δ (createPromiseClosure r (.finallyDo ctor fn false) 1)) fun a =>
        followed (run δ (createPromiseClosure r (.finallyDo ctor fn true) 1)) fun b =>
        run δ (invokeValue r recv (key "then") [.object a,.object b])
      else run δ (invokeValue r recv (key "then") [callback,callback]) := by
  simp only [PromiseFn.finallyDo,Bind.bind,run_bind,run_if,run_callable,run_object_required,run_species]

theorem run_cleanup (ctor fn : ObjectId) (reject : Bool) (v : Value) :
    run δ (promiseFinally r ctor fn reject v) =
      followed (dispatchCall δ (.object fn) .undefined []) fun value =>
      followed (run δ (promiseResolve r ctor value)) fun promise =>
      followed (run δ (createPromiseClosure r (.thunk v reject) 0)) fun thunk =>
      run δ (invokeValue r (.object promise) (key "then") [.object thunk]) := by
  simp only [promiseFinally,Bind.bind,run_bind,run_call]

theorem thunk (v : Value) :
    promiseThunk v false = .done v ∧ promiseThunk v true = .fail (.thrown v) := ⟨rfl,rfl⟩

theorem catch_error (recv rejected : Value) :
    PromiseFn.catchError r recv rejected = invokeValue r recv (key "then") [.undefined,rejected] := rfl

end Ecma262.Runtime.PromiseAudit
