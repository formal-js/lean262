module

public import Ecma262.Runtime.PromiseHandlers.Closure

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open ReferenceRecords PromiseAudit ArgumentAudit
open ArrayJoin (invoked run_invoked)
open ArrayPublic (observe)
open ProxyAudit (exact_bind)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
    {fn o ctor a b : ObjectId} {recv callback v : Value} {args : List Value}
    {out : Outcome Value} {side : Bool}
local notation "dispatch" => ecmaDispatch caller opts host policy

def catching (δ : Dispatch) (r : Realm) (recv rejected : Value) :=
  invoked δ r recv (key "then") [.undefined,rejected]

def finishing (δ : Dispatch) (r : Realm) (recv callback : Value) : Effect Value :=
  followed (expectObject recv) fun obj =>
  followed (species δ r obj r.promiseConstructor) fun ctor =>
  followed (slot Cell.callable callback) fun valid =>
    if valid then
      followed (expectObject callback) fun fn =>
      followed (make r (.finallyDo ctor fn false) 1) fun a =>
      followed (make r (.finallyDo ctor fn true) 1) fun b =>
        invoked δ r recv (key "then") [.object a,.object b]
    else invoked δ r recv (key "then") [callback,callback]

def cleanup (δ : Dispatch) (r : Realm) (ctor fn : ObjectId) (side : Bool) (v : Value) :=
  followed (dispatchCall δ (.object fn) .undefined []) fun result =>
  followed (promise δ r ctor result) fun p =>
  followed (make r (.thunk v side) 0) fun thunk =>
    invoked δ r (.object p) (key "then") [.object thunk]

theorem catch_body :
    run δ (PromiseFn.catchError r recv callback) = catching δ r recv callback :=
  run_invoked _

theorem finally_body :
    run dispatch (PromiseFn.finallyDo r recv callback) = finishing dispatch r recv callback := by
  simp only [run_finally,run_make,run_invoked,finishing]

theorem cleanup_body :
    run dispatch (promiseFinally r ctor fn side v) = cleanup dispatch r ctor fn side v := by
  simp only [run_cleanup,run_promise,run_make,run_invoked,cleanup]

/-- A callable can be retrieved from the public method table or be
one of the newly created closures, potentially from a different realm. -/
theorem invoke_code (live : Code r h fn op)
    (eq : run dispatch (builtinCall r fn op recv args opts) = sem) :
    Runs dispatch h (call (.object fn) recv args) f out ↔ observe r fn sem h f out := by
  rw [live.call_iff,active,GlobalAudit.restored,←eq]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,observe,WeakConstructors.enter,
      WeakConstructors.active,context,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,observe,WeakConstructors.enter,
      WeakConstructors.active,context,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

def publicCall (r : Realm) (label : JSString) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.promiseProto (.str label)) recv args

def Responds (δ : Dispatch) (r : Realm) (h : Heap) (label : JSString) (op : PromiseMethod)
    (recv : Value) (args : List Value) (sem : Effect Value) :=
  ∃ fn, Entry r h fn (.promiseMethod op) label 1 false ∧
    ∀ f out, Runs δ h (publicCall r label recv args) f out ↔ observe r fn sem h f out

theorem method_at (live : Record r h) (label : JSString) (op : PromiseMethod)
    (listed : (label,1,Tag.method op) ∈ methods)
    (eq : ∀ fn, run dispatch (builtinCall r fn (.promiseMethod op) recv args opts) = sem) :
    Responds dispatch r h label op recv args sem := by
  obtain ⟨fn,desc,entry⟩ := live.methodsAt _ listed
  obtain ⟨c,found,ordinary,plain,_⟩ := live.ordinary
  change StandardObjects.own h r.promiseProto (.str label) = some _ at desc
  simp only [StandardObjects.own,found,Option.bind_some,StandardObjects.Attributes.data] at desc
  have read : TemplateAudit.Exact dispatch h (get r.promiseProto (.str label)) h (.object fn) :=
    ProxyAudit.exact_data found (by
      simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody]) desc _
  refine ⟨_,entry,?_⟩
  intro last result
  simp only [publicCall,Bind.bind,exact_bind read]
  exact invoke_code entry.code (eq fn)

theorem public_catch (live : Record r h) (recv : Value) (args : List Value) :
    Responds dispatch r h (lit "catch") .catchError recv args
      (catching dispatch r recv (argument args 0)) :=
  method_at live _ _ (.head _) (fun _ => catch_body)

theorem public_finally (live : Record r h) (recv : Value) (args : List Value) :
    Responds dispatch r h (lit "finally") .finallyDo recv args
      (finishing dispatch r recv (argument args 0)) :=
  method_at live _ _ (.tail _ (.head _)) (fun _ => finally_body)

theorem cleanup_call (live : Code r h a (.promiseClosure (.finallyDo ctor fn side))) :
    Runs dispatch h (call (.object a) recv args) f out ↔
      observe r a (cleanup dispatch r ctor fn side (argument args 0)) h f out :=
  invoke_code live cleanup_body

def restore (side : Bool) (v : Value) : Outcome Value :=
  if side then .error (.thrown v) else .ok v

/-- A continuation ignores both its caller-supplied this value and all
arguments. The exact original reason, including undefined, is thrown. -/
theorem restore_call (live : Code r h a (.promiseClosure (.thunk v side))) :
    Runs dispatch h (call (.object a) recv args) f out ↔ f = h ∧ out = restore side v := by
  have code : builtinCall r a (.promiseClosure (.thunk v side)) recv args opts =
      Program.endWith (restore side v) := by cases side <;> rfl
  rw [invoke_code live (congrArg (run dispatch) code)]
  cases side <;> cases out <;>
    simp only [observe,run,ArrayInstances.done_iff,restore] <;>
    simp
  · constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  · constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,pub,rfl⟩
      obtain ⟨rfl,rfl⟩ := pub
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.PromiseHandlers
