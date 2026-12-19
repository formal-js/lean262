module

public import Ecma262.Runtime.PromiseAudit.Records
public import Ecma262.Runtime.CollectionInstances

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords
open ArgumentAudit (run_inspect inspect expectObject run_object_required followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r caller owner : Realm} {h f mid : Heap} {target obj : ObjectId} {exec : Value}
    {δ : Dispatch} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {i : Nat}

def select (δ : Dispatch) (r : Realm) (target : ObjectId) : Effect ObjectId :=
  followed (method δ target (.get (key "prototype") (.object target))) fun
    | .object proto => success proto
    | _ => followed (run δ (getFunctionRealm r target)) fun other => success other.promiseProto

theorem run_select :
    run δ (getPrototypeFromConstructor r target Realm.promiseProto) = select δ r target := by
  simp only [getPrototypeFromConstructor,select,Runtime.get,Bind.bind,pure,run_bind,run_invoke]
  apply congrArg (followed _)
  funext value
  cases value <;> simp only [run_done,run_bind]

theorem override {proto : ObjectId}
    (found : Runs δ h (get target (key "prototype")) f (.ok (.object proto))) :
    select δ r target h f (.ok proto) := by
  exact .inl ⟨f,_,Conventions.method_iff.mp found,rfl,rfl⟩

theorem fallback {val : Value} {c : Cell}
    (found : Runs δ h (get target (key "prototype")) f (.ok val))
    (primitive : ∀ o, val ≠ .object o) (live : f.objects target = some c)
    (whereFrom : c.realm = some owner) :
    select δ r target h f (.ok owner.promiseProto) := by
  refine .inl ⟨f,val,Conventions.method_iff.mp found,?_⟩
  cases val
  case object o => exact False.elim (primitive o rfl)
  all_goals exact .inl ⟨_,_,CollectionInstances.realm_of r owner live whereFrom,rfl,rfl⟩

theorem Installed.select (live : Installed r h i) :
    PromiseAudit.select (ecmaDispatch caller opts host policy) r r.promiseConstructor h h
      (.ok r.promiseProto) := by
  apply override
  refine .step (.invoke live.ctor (body := ordinaryGet r.promiseConstructor
    (key "prototype") (.object r.promiseConstructor)) rfl ?_) .done
  exact .step (.invoke live.ctor (body := .done ((linked r i).base.own (key "prototype"))) rfl .done) .done

/-- Separation between absent slots, the empty pending result, and an
actual ECMAScript value (possibly undefined) on either settlement. -/
def result : PromiseState → Option Value
  | .pending .. => none
  | .fulfilled v | .rejected v => some v

def reactions : PromiseState → Option (List PromiseReaction × List PromiseReaction)
  | .pending fs rs => some (fs,rs)
  | .fulfilled _ | .rejected _ => none

theorem state (s : PromiseState) :
    (result s = none ↔ ∃ fs rs, s = .pending fs rs) ∧
    (∀ v, result s = some v ↔ s = .fulfilled v ∨ s = .rejected v) ∧
    (∀ fs rs, reactions s = some (fs,rs) ↔ s = .pending fs rs) ∧
    (reactions s = none ↔ ∃ v, s = .fulfilled v ∨ s = .rejected v) := by
  cases s <;> simp [result,reactions]

def initial (proto : ObjectId) : Cell :=
  {base := Ordinary.create (some proto),promise := some {state := .pending [] [],handled := false}}

theorem brand (v : Value) : run δ (isPromise v) = slot Cell.hasPromiseState v := by
  cases v <;> simp only [isPromise,slot,Bind.bind,pure,run_bind,run_done,run_read]

theorem pending (proto o : ObjectId) (h : Heap) (δ : Dispatch) :
    let c := initial proto
    let after := h.set o c
    c.flavor = .ordinary ∧ c.typedArray = none ∧ c.base.prototype = some proto ∧
    c.base.extensible = true ∧ c.base.order = [] ∧ (∀ k, c.base.own k = none) ∧
    (∃ slots, c.promise = some slots ∧ slots.state = .pending [] [] ∧
      result slots.state = none ∧ reactions slots.state = some ([],[]) ∧ slots.handled = false) ∧
    Runs δ after (isPromise (.object o)) after (.ok true) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,⟨_,rfl,rfl,rfl,rfl,rfl⟩,.step (.read (Heap.get_set _ _ _)) .done⟩

theorem ordinary (proto o : ObjectId) (caller : Realm) (opts : ScriptSyntax.Options)
    (host : Host) (policy : Option Sort.Policy) (stack : ContextStack) (m : Method α) :
    (ecmaDispatch caller opts host policy).body stack o (initial proto) m =
      ordinaryBody o (initial proto) m := RegExpInstances.ecma _ _ _ _ _ _ _ _ rfl rfl

def pair (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect (ObjectId × ObjectId) :=
  followed (fresh (.once (some obj))) fun recId =>
  followed (run δ (createPromiseClosure r (.resolve recId false) 1)) fun resolve =>
  followed (run δ (createPromiseClosure r (.resolve recId true) 1)) fun reject =>
    success (resolve,reject)

theorem run_pair : run δ (createResolvingFunctions r obj) = pair δ r obj := by
  simp only [createResolvingFunctions,pair,Bind.bind,pure,run_bind,run_new,run_done]

def deliver (δ : Dispatch) (r : Realm) (o reject : ObjectId) : Outcome Value → Effect ObjectId
  | .ok _ => success o
  | .error err =>
    followed (run δ (thrownValue r err)) fun reason =>
    followed (dispatchCall δ (.object reject) .undefined [reason]) fun _ =>
      success o

def execute (δ : Dispatch) (r : Realm) (exec : Value) (obj : ObjectId) : Effect ObjectId :=
  followed (pair δ r obj) fun (resolve,reject) =>
    inspect (dispatchCall δ exec .undefined [.object resolve,.object reject]) (deliver δ r obj reject)

/-- Never inspect the returned value of the executor. On a throw, invoke
the reject function on the heap left by the executor, preserving any
earlier consumption of the pair's common record. -/
def create (δ : Dispatch) (r : Realm) (target : ObjectId) (exec : Value) : Effect ObjectId :=
  followed (slot Cell.callable exec) fun valid =>
    if valid then
      followed (select δ r target) fun proto =>
      followed (allocate (initial proto)) fun o =>
      execute δ r exec o
    else ReferenceRecords.failure .typeError

theorem run_create :
    run δ (promiseConstructor r (some target) exec) = create δ r target exec := by
  simp only [promiseConstructor,create,Bind.bind,pure,run_callable,run_bind,
    run_select,run_alloc,run_pair,run_if,run_raise]
  apply congrArg (followed _)
  funext valid
  cases valid
  · rfl
  simp only [execute]
  apply congrArg (followed _)
  funext proto
  apply congrArg (followed _)
  funext o
  apply congrArg (followed _)
  funext pair
  rw [←run_bind,run_inspect,run_call]
  apply congrArg (inspect _)
  funext report
  cases report <;> simp only [deliver,run_bind,run_call,run_done]

end Ecma262.Runtime.PromiseAudit
