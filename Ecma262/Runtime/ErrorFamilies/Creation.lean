module

public import Ecma262.Runtime.ErrorFamilies.Dispatch
public import Ecma262.Runtime.ArgumentAudit.Spread
public import Ecma262.Runtime.OperatorsAudit.Coercion
public import Ecma262.Runtime.CollectionInstances

@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open ReferenceRecords OperatorsAudit
open ArgumentAudit (followed_assoc run_list run_sync)
open Instances (initializeError)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r owner : Realm} {h f mid : Heap} {fn o target p : ObjectId}
    {k : ErrorKind} {args : List Value} {nt : Option ObjectId} {out : Outcome ObjectId}

/-- Every constructor-specific property is writable, non-enumerable,
and configurable. Retain both the internal method and the check. -/
def put (δ : Dispatch) (o : ObjectId) (name : Key) (v : Value) : Effect Unit :=
  followed (method δ o (.defineOwn name
    ⟨.data (some v) (some true),some false,some true⟩)) fun ok =>
    if ok then success () else ReferenceRecords.failure .typeError

theorem run_put (name : Key) (v : Value) :
    run δ (createNonEnumerableDataPropertyOrThrow o name v) = put δ o name v := by
  simp only [createNonEnumerableDataPropertyOrThrow,definePropertyOrThrow,
    checkSuccess,dataDescriptor,Bind.bind,run_bind,run_invoke,put]
  apply congrArg (followed _)
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

def cause (δ : Dispatch) (o : ObjectId) : Value → Effect Unit
  | .object opts =>
    followed (method δ opts (.has (key "cause"))) fun present =>
    if present then
      followed (method δ opts (.get (key "cause") (.object opts))) fun v =>
        put δ o (key "cause") v
    else success ()
  | _ => success ()

theorem run_cause (options : Value) :
    run δ (installErrorCause o options) = cause δ o options := by
  cases options <;> first | exact run_done _ | skip
  simp only [installErrorCause,cause,Runtime.get,hasProperty,Bind.bind,pure,
    run_bind,run_invoke,run_if,run_put,run_done]

def message (δ : Dispatch) (r : Realm) (o : ObjectId) (v : Value) : Effect Unit :=
  if v ≠ .undefined then
    followed (coercion δ (toJSString r.options v)) fun s => put δ o (key "message") (.string s)
  else success ()

def errors (δ : Dispatch) (r : Realm) (o : ObjectId) (iterable : Value) : Effect Unit :=
  followed (ArgumentAudit.sync δ r iterable) fun it =>
  followed (ArgumentAudit.Collect δ r it []) fun items =>
  followed (run δ (createArrayFromList r items)) fun array =>
  put δ o (key "errors") (.object array)

def fields (δ : Dispatch) (r : Realm) (o : ObjectId) (k : ErrorKind)
    (args : List Value) : Effect Unit :=
  match k with
  | .suppressed =>
    followed (put δ o (key "error") (argument args 0)) fun _ =>
      put δ o (key "suppressed") (argument args 1)
  | .aggregate =>
    followed (cause δ o (argument args 2)) fun _ =>
      errors δ r o (argument args 0)
  | _ => cause δ o (argument args 1)

/-- The positions are determined by the signatures, independently of
the argument list length or the displayed function length. -/
def messageIndex : ErrorKind → Nat
  | .aggregate => 1
  | .suppressed => 2
  | _ => 0

def initialization (δ : Dispatch) (r : Realm) (k : ErrorKind) (args : List Value)
    (o : ObjectId) : Effect Unit :=
  followed (message δ r o (argument args (messageIndex k))) fun _ => fields δ r o k args

theorem run_initialize :
    run δ (initializeError r k args o) =
      followed (initialization δ r k args o) fun _ => success o := by
  rw [initialization,message,followed_assoc]
  have arity : k.arity - 1 = messageIndex k := by cases k <;> rfl
  simp only [initializeError,arity,Bind.bind,pure,run_bind,run_if,run_coercion,
    run_put,installSuppressed]
  split
  · simp only [followed_assoc]
    apply congrArg (followed _)
    funext text
    apply congrArg (followed _)
    funext _
    cases k <;> simp only [fields,errors,run_bind,run_cause,run_sync,run_list,run_put,
      run_done,followed_assoc,run_if] <;> rfl
  · rw [followed_success]
    cases k <;> simp only [fields,errors,run_bind,run_cause,run_sync,run_list,run_put,
      run_done,followed_assoc,run_if] <;> rfl

def select (δ : Dispatch) (r : Realm) (k : ErrorKind) (target : ObjectId) : Effect ObjectId :=
  followed (method δ target (.get (key "prototype") (.object target))) fun
    | .object proto => success proto
    | _ => followed (run δ (getFunctionRealm r target)) fun owner => success (owner.errorProto k)

theorem run_select :
    run δ (getPrototypeFromConstructor r target (fun owner => owner.errorProto k)) =
      select δ r k target := by
  simp only [getPrototypeFromConstructor,select,Runtime.get,Bind.bind,pure,run_bind,run_invoke]
  apply congrArg (followed _)
  funext value
  cases value <;> simp only [run_done,run_bind]

/-- In any run, [[ErrorData]] is present at allocation even for a derived
NewTarget. Its sole possible value is undefined, represented by presence.
The exact same object is returned on successful initialization. -/
def create (δ : Dispatch) (r : Realm) (target : ObjectId) (k : ErrorKind)
    (args : List Value) : Effect ObjectId :=
  followed (select δ r k target) fun proto =>
  followed (allocate (errorCell proto)) fun obj =>
  followed (initialization δ r k args obj) fun _ => success obj

theorem run_constructor :
    run δ (errorConstructor r fn nt k args) = create δ r (nt.getD fn) k args := by
  change run δ (Program.bind (getPrototypeFromConstructor r (nt.getD fn)
    (fun realm => realm.errorProto k)) (fun proto =>
      Program.bind (alloc (errorCell proto)) (initializeError r k args))) = _
  simp only [create,run_bind,run_alloc,run_select,run_initialize]

theorem created :
    Runs δ h (errorConstructor r fn nt k args) f (.ok o) ↔
      ∃ mid proto, select δ r k (nt.getD fn) h mid (.ok proto) ∧ mid.objects o = none ∧
        initialization δ r k args o (mid.set o (errorCell proto)) f (.ok ()) := by
  change run δ _ _ _ _ ↔ _
  rw [run_constructor,create,followed_ok]
  constructor
  · rintro ⟨_,_,lookup,later⟩
    obtain ⟨_,_,⟨_,fresh,rfl,eq⟩,init⟩ := followed_ok.mp later
    cases eq
    obtain ⟨_,_,fields,rfl,eq⟩ := followed_ok.mp init
    cases eq
    exact ⟨_,_,lookup,fresh,fields⟩
  · rintro ⟨_,_,lookup,fresh,fields⟩
    exact ⟨_,_,lookup,.inl ⟨_,o,⟨_,fresh,rfl,rfl⟩,.inl ⟨_,_,fields,rfl,rfl⟩⟩⟩

theorem failed {err : Abrupt} :
    Runs δ h (errorConstructor r fn nt k args) f (.error err) ↔
      select δ r k (nt.getD fn) h f (.error err) ∨
      ∃ mid proto o, select δ r k (nt.getD fn) h mid (.ok proto) ∧ mid.objects o = none ∧
        initialization δ r k args o (mid.set o (errorCell proto)) f (.error err) := by
  change run δ _ _ _ _ ↔ _
  rw [run_constructor,create,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,_,lookup,later⟩
    rcases followed_error.mp later with ⟨_,_,_,eq⟩|⟨_,_,⟨_,fresh,rfl,eq⟩,init⟩
    · contradiction
    cases eq
    rcases followed_error.mp init with bad|⟨_,_,_,_,eq⟩
    · exact ⟨_,_,_,lookup,fresh,bad⟩
    · contradiction
  · rintro ⟨_,_,o,lookup,fresh,fields⟩
    exact ⟨_,_,lookup,.inl ⟨_,o,⟨_,fresh,rfl,rfl⟩,.inr ⟨_,fields,rfl⟩⟩⟩

theorem override (k : ErrorKind) (r : Realm)
    (lookup : Runs δ h (Runtime.get target (key "prototype")) mid (.ok (.object p))) :
    select δ r k target h mid (.ok p) := by
  rw [←run_select]
  exact Runs.bind_normal lookup .done

theorem fallback (k : ErrorKind) {value : Value} {after : Heap}
    (lookup : Runs δ h (Runtime.get target (key "prototype")) mid (.ok value))
    (primitive : ∀ p, value ≠ .object p)
    (home : Runs δ mid (getFunctionRealm r target) after (.ok owner)) :
    select δ r k target h after (.ok (owner.errorProto k)) := by
  rw [←run_select]
  apply Runs.bind_normal lookup
  cases value <;> first | exact Runs.bind_normal home .done | exact (primitive _ rfl).elim

end Ecma262.Runtime.ErrorFamilies
