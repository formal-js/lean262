module

public import Ecma262.Runtime.ClassAudit.Elements
public import Ecma262.Runtime.DestructuringAudit.Object

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ReferenceRecords ClassDefinition
open ArgumentAudit (followed_assoc)
open DestructuringAudit (define run_define)

variable {δ : Dispatch} {r : Realm} {ctor obj : ObjectId}

def sequence (f : α → Effect Unit) : List α → Effect Unit
  | [] => success ()
  | x :: xs => followed (f x) fun _ => sequence f xs

theorem sequence_append (f : α → Effect Unit) (xs ys : List α) :
    sequence f (xs ++ ys) = followed (sequence f xs) (fun _ => sequence f ys) := by
  induction xs with
  | nil => simp [sequence,followed_success]
  | cons x xs ih => simp only [List.cons_append,sequence,followed_assoc,ih]

/-- An arbitrary prefix may have run when the initializer at the next
position throws. No member of the suffix can be run on that branch. -/
theorem sequence_throw (f : α → Effect Unit) (xs ys : List α)
    (ran : sequence f xs h mid (.ok ())) (failure : f x mid final (.error err)) :
    sequence f (xs ++ x :: ys) h final (.error err) := by
  rw [sequence_append]
  exact .inl ⟨_,_,ran,.inr ⟨_,failure,rfl⟩⟩

def runEach (xs : List α) (f : α → Program Unit) : Program Unit := do
  for x in xs do f x

theorem run_each (xs : List α) (f : α → Program Unit) :
    run δ (runEach xs f) = sequence (fun x => run δ (f x)) xs := by
  induction xs with
  | nil => exact run_done _
  | cons x xs ih =>
    unfold runEach at *
    simp only [List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,run_done,followed_success,
      sequence] at *
    rw [ih]

def addField (δ : Dispatch) (r : Realm) (obj : ObjectId) (record : ClassFieldDefinition) :
    Effect Unit :=
  followed (match record.initializer with
    | some fn => dispatchCall δ (.object fn) (.object obj) []
    | none => success .undefined) fun value =>
      match record.name with
      | .inl key => define δ obj key value
      | .inr privateName => run δ (privateFieldAdd r obj privateName value)

theorem run_addField (record : ClassFieldDefinition) :
    run δ (defineField r obj record) = addField δ r obj record := by
  obtain ⟨(_|_),(_|_)⟩ := record
  all_goals simp only [defineField,addField,Bind.bind,pure,run_bind,run_done,run_call,run_define]

def addStatic (δ : Dispatch) (r : Realm) (ctor : ObjectId) : StaticElement → Effect Unit
  | .field f => addField δ r ctor f
  | .block b => followed (dispatchCall δ (.object b.bodyFunction) (.object ctor) [])
      fun _ => success ()

def addPrivate (δ : Dispatch) (r : Realm) (obj : ObjectId)
    (entry : PrivateName × PrivateMethod) :=
  run δ (privateMethodOrAccessorAdd r obj entry.1 entry.2)

def installPrivate (r : Realm) (obj : ObjectId) (methods : Methods) : Program Unit :=
  runEach methods fun (name,method) => privateMethodOrAccessorAdd r obj name method

def installStatics (r : Realm) (ctor : ObjectId) (statics : List StaticElement) : Program Unit :=
  runEach statics fun
    | .field f => defineField r ctor f
    | .block b => do
      let _ ← call (.object b.bodyFunction) (.object ctor)
      pure ()

theorem run_installPrivate (methods : Methods) :
    run δ (installPrivate r obj methods) = sequence (addPrivate δ r obj) methods := by
  rw [installPrivate,run_each]
  rfl

theorem run_installStatics (statics : List StaticElement) :
    run δ (installStatics r ctor statics) = sequence (addStatic δ r ctor) statics := by
  rw [installStatics,run_each]
  congr 1
  funext item
  cases item <;> simp only [Bind.bind,pure,run_bind,run_call,run_addField,run_done,addStatic]


def initializeClass (δ : Dispatch) (r : Realm) (ctor : ObjectId) (els : Elements) : Effect Unit :=
  followed (objectSlot ctor) fun cell =>
  followed (writeSlot ctor {cell with
     privateMethods := els.instanceMethods, fields := els.instanceFields}) fun _ =>
  followed (sequence (addPrivate δ r ctor) els.staticMethods) fun _ =>
  sequence (addStatic δ r ctor) els.staticElements

theorem run_initializeClass (els : Elements) :
    run δ (initializeElements r ctor els) = initializeClass δ r ctor els := by
  have regroup : initializeElements r ctor els = (do
    write ctor {← read ctor with privateMethods := els.instanceMethods, fields := els.instanceFields}
    installPrivate r ctor els.staticMethods
    installStatics r ctor els.staticElements) := by
    simp only [initializeElements,installPrivate,installStatics,runEach,Bind.bind,pure,Program.bind_assoc]
    iterate 3 (congr 1; funext a)
    conv => rhs; whnf
    congr 1
    congr 1
    funext e u
    cases e <;> simp only [Program.bind_assoc] <;> rfl
  rw [regroup]
  simp only [Bind.bind,run_bind,run_read,run_write,run_installPrivate,run_installStatics,initializeClass]

def instanceInit (δ : Dispatch) (r : Realm) (obj ctor : ObjectId) : Effect Unit :=
  followed (objectSlot ctor) fun cell =>
  followed (sequence (addPrivate δ r obj) cell.privateMethods) fun _ =>
  followed (objectSlot ctor) fun late =>
  sequence (addField δ r obj) late.fields

theorem run_instance :
    run δ (initializeInstanceElements r obj ctor) = instanceInit δ r obj ctor := by
  have regroup : initializeInstanceElements r obj ctor = (do
    installPrivate r obj (← read ctor).privateMethods
    runEach (← read ctor).fields (defineField r obj)) := by
    simp only [initializeInstanceElements,installPrivate,runEach,Bind.bind,pure,Program.bind_assoc]
    rfl
  rw [regroup]
  simp only [Bind.bind,run_bind,run_read,run_installPrivate,run_each,run_addField,instanceInit]


/-- Derived default constructors pass the argument list unchanged to
the current superclass. Base constructors allocate from newTarget. -/
def createInstance (δ : Dispatch) (r : Realm) (ctor newTarget : ObjectId)
    (args : List Value) : ConstructorKind → Effect ObjectId
  | .base => run δ (ordinaryCreateFromConstructor r newTarget Realm.objectProto)
  | .derived => followed (method δ ctor .getProto) fun
    | none => ReferenceRecords.failure .typeError
    | some parent => followed (slot Cell.constructor (.object parent)) fun ok =>
        if ok then method δ parent (.construct args newTarget) else ReferenceRecords.failure .typeError

def defaultCtor (δ : Dispatch) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (args : List Value) : Effect ObjectId :=
  match nt with
  | none => ReferenceRecords.failure .typeError
  | some newTarget =>
    followed (objectSlot ctor) fun c =>
    followed (createInstance δ r ctor newTarget args c.constructorKind) fun result =>
    followed (instanceInit δ r result ctor) fun _ => success result

theorem run_default (nt : Option ObjectId) (args : List Value) :
    run δ (defaultClassConstructor r ctor nt args) = defaultCtor δ r ctor nt args := by
  cases nt with
  | none => exact run_raise _
  | some newTarget =>
    simp only [defaultClassConstructor,defaultCtor,Bind.bind,pure,run_bind,run_read]
    congr 1
    funext cell
    cases cell.constructorKind with
    | base => simp only [createInstance,run_bind,run_instance,run_done]
    | derived =>
      simp only [createInstance,run_bind,run_invoke,followed_assoc]
      congr 1
      funext parent
      cases parent with
      | none => simp only [followed_failure]; exact run_raise _
      | some p =>
        simp only [run_bind,run_constructor,followed_assoc]
        congr 1
        funext ok
        cases ok
        · simp only [Bool.false_eq_true,ite_false,followed_failure,run_raise]
        · simp only [ite_true,run_bind,run_instance,run_done,construct,run_invoke,Option.getD]

end Ecma262.Runtime.ClassAudit
