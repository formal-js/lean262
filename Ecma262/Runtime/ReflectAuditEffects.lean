module

public import Ecma262.Runtime.ReflectAuditInstallation
public import Ecma262.Runtime.ReferenceRecords.Calls

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open ReferenceRecords
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def asPrototype : Value → Effect (Option ObjectId)
  | .object p => success (some p)
  | .null => success none
  | _ => failure .typeError

theorem prototype (v : Value) : run δ (asProto v) = asPrototype v := by
  cases v <;> first | exact run_done _ | exact run_raise _

theorem key_step (v : Value) : run δ (propertyKey r v) = convert δ r v := by
  cases v <;> first | rfl | exact run_done _

def answer (b : Bool) : Effect Value := success (.boolean b)

def arguments (δ : Dispatch) (r : Realm) (v : Value) : Effect (List Value) :=
  run δ (createListFromArrayLike r v Program.done)

/-- Callability is checked before reading the list's length. The tail-call
preparation acts on the context stack left by the argument reads. -/
def applySteps (δ : Dispatch) (r : Realm) (fn : ObjectId) (receiver supplied : Value) : Effect Value :=
  followed (objectSlot fn) fun cell =>
    if cell.callable then
      followed (arguments δ r supplied) fun items =>
      followed releaseFrame fun _ => dispatchCall δ (.object fn) receiver items
    else failure .typeError

/-- Absence is the only case in which the second constructor test is
skipped. Passing undefined explicitly is an error. -/
def newTarget (fn : ObjectId) : Option Value → Effect ObjectId
  | none => success fn
  | some (.object id) => followed (objectSlot id) fun c =>
      if c.constructor then success id else failure .typeError
  | _ => failure .typeError

def constructSteps (δ : Dispatch) (r : Realm) (fn : ObjectId) (supplied : Value)
    (nt : Option Value) : Effect Value :=
  followed (objectSlot fn) fun cell =>
    if cell.constructor then
      followed (newTarget fn nt) fun actual =>
      followed (arguments δ r supplied) fun items =>
      followed (method δ fn (.construct items actual)) fun fresh => success (.object fresh)
    else failure .typeError

def steps (δ : Dispatch) (r : Realm) (op : ReflectMethod) (obj : ObjectId) (rest : List Value) :
    Effect Value :=
  let keyArg := argument rest 0
  let item := argument rest 1
  let target := Value.object obj
  match op with
  | .apply => applySteps δ r obj keyArg item
  | .construct => constructSteps δ r obj keyArg rest[1]?
  | .defineProperty =>
    followed (convert δ r keyArg) fun k =>
    followed (run δ (toPropertyDescriptor r item)) fun d =>
    followed (method δ obj (.defineOwn k d)) answer
  | .deleteProperty =>
    followed (convert δ r keyArg) fun k => followed (method δ obj (.delete k)) answer
  | .get =>
    followed (convert δ r keyArg) fun k => method δ obj (.get k (rest[1]?.getD target))
  | .getOwnPropertyDescriptor =>
    followed (convert δ r keyArg) fun k =>
    followed (method δ obj (.own k)) fun desc =>
    run δ (fromPropertyDescriptor r (desc.map fullDescriptor))
  | .getPrototypeOf =>
    followed (method δ obj .getProto) fun proto => success (protoValue proto)
  | .has =>
    followed (convert δ r keyArg) fun k => followed (method δ obj (.has k)) answer
  | .isExtensible => followed (method δ obj .extensible) answer
  | .ownKeys =>
    followed (method δ obj .ownKeys) fun ks =>
    followed (run δ (createArrayFromList r (ks.map keyValue))) fun a => success (.object a)
  | .preventExtensions => followed (method δ obj .prevent) answer
  | .set =>
    followed (convert δ r keyArg) fun k =>
    followed (method δ obj (.set k item (rest[2]?.getD target))) answer
  | .setPrototypeOf =>
    followed (asPrototype keyArg) fun proto =>
    followed (method δ obj (.setProto proto)) answer

def raw (δ : Dispatch) (r : Realm) (op : ReflectMethod) : List Value → Effect Value
  | .object obj :: rest => steps δ r op obj rest
  | _ => failure .typeError

theorem apply_steps :
    run δ (Reflect.apply r (.object fn) recv value) = applySteps δ r fn recv value := by
  simp only [Reflect.apply,Bind.bind,run_bind,run_callable,slot,Ecma262.Runtime.ReferenceRecords.followed_followed,followed_success,applySteps]
  congr 1
  funext cell
  cases ok : cell.callable
  · exact run_raise _
  · simp only [ite_true,run_bind,run_prepare,run_call,arguments]

theorem construct_steps (arg : Option Value) :
    run δ (Reflect.construct r (.object fn) value arg) = constructSteps δ r fn value arg := by
  simp only [Reflect.construct,Bind.bind,run_bind,run_constructor,slot,Ecma262.Runtime.ReferenceRecords.followed_followed,followed_success,
    constructSteps]
  congr 1
  funext cell
  cases ok : cell.constructor
  · exact run_raise _
  · rcases arg with _|(_|_|_|_|_|_|_|nt) <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,newTarget,followed_failure,followed_success,
        run_bind,run_constructor,slot,Ecma262.Runtime.ReferenceRecords.followed_followed,Option.getD_some,Option.getD_none,
        requireObject,run_raise,run_done,pure,Runtime.construct,run_invoke,arguments] <;>
      first | rfl | skip
    congr 1
    funext c
    cases c.constructor <;> simp only [ite_true,Bool.false_eq_true,ite_false,run_bind,
      run_done,run_raise,run_invoke,followed_success,followed_failure]

theorem object_steps (op : ReflectMethod) (o : ObjectId) (rest : List Value) :
    run δ (reflectMethod r op (.object o :: rest)) = steps δ r op o rest := by
  cases op
  · exact apply_steps
  · exact construct_steps _
  all_goals
    simp only [reflectMethod,steps,argument,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,Reflect.defineProperty,Reflect.deleteProperty,Reflect.get,
      Reflect.getOwnPropertyDescriptor,Reflect.getPrototypeOf,Reflect.has,Reflect.isExtensible,
      Reflect.ownKeys,Reflect.preventExtensions,Reflect.set,Reflect.setPrototypeOf,descriptorObject,
      hasProperty,isExtensible,requireObject,pure,Bind.bind,run_bind,run_done,followed_success,
      key_step,run_invoke,prototype] <;> rfl

theorem exact_steps : run δ (reflectMethod r op args) = raw δ r op args := by
  cases args with
  | nil => cases op <;> exact run_raise _
  | cons a rest =>
    cases a <;> first | exact object_steps op _ rest | (cases op <;> exact run_raise _)

end Ecma262.Runtime.ReflectAudit
