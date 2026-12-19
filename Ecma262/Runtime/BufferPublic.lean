module

public import Ecma262.Runtime.ArgumentAudit.Iterator
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.BufferConstructors

@[expose] public section

namespace Ecma262.Runtime.BufferPublic
open StandardObjects ReferenceRecords WeakConstructors BufferConstructors
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Link (r : Realm) (h : Heap) (shared : Bool) (label : JSString) (arity : Nat)
    (op : ArrayBufferMethod) (fn : ObjectId) :=
  own h (proto shared r) (.str label) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (.arrayBuffer op) label arity false

def publicCall (r : Realm) (shared : Bool) (label : JSString) (recv : Value) (args : List Value) :
    Program Value := do
  call (← get (proto shared r) (.str label)) recv args

variable {r initial : Realm} {h final : Heap} {shared : Bool} {access : SharedAccess}
  {op : ArrayBufferMethod} {fn : ObjectId} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {name : JSString} {arity : Nat} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem lookup (ins : Record r h shared access) (link : Link r h shared name arity op fn) :
    TemplateAudit.Exact dispatch h (get (proto shared r) (.str name)) h (.object fn) := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
  have desc := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  apply ProxyAudit.exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]

theorem entry (ins : Record r h shared access)
    (listed : (name,some arity,op) ∈ arrayBufferProperties shared) :
    ∃ fn, Link r h shared name arity op fn := by
  obtain ⟨fn,label,prop,eq,entry⟩ := ins.methods _ listed
  have same : label = name := Subtype.ext eq
  subst label
  exact ⟨fn,prop,entry⟩

theorem action (entry : Entry r h fn (.arrayBuffer op) name arity false)
    (body : run dispatch (arrayBufferMethod r op recv args) = sem) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
      ArrayPublic.observe r fn sem h final out := by
  rw [entry.call_iff,wrap,GlobalAudit.restored,← body]
  change (∃ m, Runs _ _ (exposeThrow r (arrayBufferMethod r op recv args)) m out ∧ _) ↔ _
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem all_methods (ins : Record r h shared access)
    (listed : (name,some arity,op) ∈ arrayBufferProperties shared)
    (body : run dispatch (arrayBufferMethod r op recv args) = sem) :
    ∃ fn, Link r h shared name arity op fn ∧
      ∀ final out, Runs dispatch h (publicCall r shared name recv args) final out ↔
        ArrayPublic.observe r fn sem h final out := by
  obtain ⟨fn,link⟩ := entry ins listed
  refine ⟨fn,link,?_⟩
  intro final out
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get (proto shared r) (.str name)) (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read]
  exact action link.2 body

def receiver (recv : Value) (shared : Bool) : Effect (ObjectId × BufferSlots) :=
  followed (ArgumentAudit.expectObject recv) fun obj =>
  followed (objectSlot obj) fun c =>
  match c.buffer with
  | none => failure .typeError
  | some b => if b.isShared == shared then success (obj,b) else failure .typeError

theorem run_receiver : run δ (arrayBufferReceiver recv shared) = receiver recv shared := by
  simp only [arrayBufferReceiver,receiver,Bind.bind,run_bind,ArgumentAudit.run_object_required,run_read]
  apply congrArg (followed _)
  funext o
  apply congrArg (followed _)
  funext c
  cases c.buffer with
  | none => exact run_raise _
  | some b =>
    cases eq : b.isShared == shared <;> simp only [eq,ite_true,Bool.false_eq_true,ite_false,pure,
      run_raise,run_done]

end Ecma262.Runtime.BufferPublic
