module

public import Ecma262.Runtime.PromiseStatics.Try
public import Ecma262.Runtime.PromiseStatics.Resolvers

@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open StandardObjects ReferenceRecords
open PromiseAudit (Entry Record)
open WeakConstructors (enter)
open CollectionAbrupt (expose_error)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Op where
  | resolve | reject | tryCall | withResolvers

def Op.method : Op → PromiseMethod
  | .resolve => .resolve
  | .reject => .reject
  | .tryCall => .tryCall
  | .withResolvers => .withResolvers

def Op.label : Op → JSString
  | .resolve => lit "resolve"
  | .reject => lit "reject"
  | .tryCall => lit "try"
  | .withResolvers => lit "withResolvers"

def Op.arity : Op → Nat
  | .withResolvers => 0
  | _ => 1

theorem Op.listed (op : Op) :
    (op.label,op.arity,PromiseAudit.Tag.method op.method) ∈ PromiseAudit.statics ∧
    (op.label,op.arity,op.method) ∈ promiseStaticMethods := by
  cases op <;> decide

def operation (δ : Dispatch) (r : Realm) (op : Op) (recv : Value) (args : List Value) :
    Effect Value :=
  match op with
  | .resolve =>
    match recv with
    | .object ctor => wrap (resolution δ r ctor (argument args 0))
    | _ => failure .typeError
  | .reject => wrap (settle δ r recv (argument args 0) true)
  | .tryCall => attempt δ r recv (argument args 0) args.tail
  | .withResolvers => resolvers δ r recv

def Link (r : Realm) (h : Heap) (op : Op) (fn : ObjectId) : Prop :=
  own h r.promiseConstructor (.str op.label) = some (Attributes.data {} (.object fn)) ∧
    Entry r h fn (.promiseMethod op.method) op.label op.arity false

def publicCall (r : Realm) (op : Op) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.promiseConstructor (.str op.label)) recv args

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {fn : ObjectId}
    {op : Op} {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem run_method :
    run dispatch (promiseMethod r op.method recv args) = operation dispatch r op recv args := by
  cases op with
  | resolve => exact resolve
  | reject => exact reject
  | tryCall => exact try_call
  | withResolvers => exact with_resolvers

theorem entry (ins : Record r h) (op : Op) : ∃ fn, Link r h op fn :=
  ins.staticsAt _ op.listed.1

theorem lookup (ins : Record r h) (link : Link r h op fn) :
    TemplateAudit.Exact dispatch h (get r.promiseConstructor (.str op.label)) h (.object fn) := by
  obtain ⟨c,live,_,kind,_⟩ := ins.ctor.live
  have desc := link.1
  simp only [own,live,Option.bind_some,Attributes.data] at desc
  apply ProxyAudit.exact_data live _ desc
  simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,ordinaryBody]

theorem observed (ins : Record r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op recv args) final out ↔
      ArrayPublic.observe r fn (operation dispatch r op recv args) h final out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get r.promiseConstructor (.str op.label)) (fun f => call f recv args))
    _ _ ↔ _
  rw [ProxyAudit.exact_bind read,link.2.code.call_iff,PromiseAudit.active,
    GlobalAudit.restored,← run_method]
  change (∃ m, Runs _ _ (exposeThrow r (promiseMethod r op.method recv args)) m out ∧ _) ↔ _
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,
      PromiseAudit.context,WeakConstructors.active,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem installed (ins : Record r h) (op : Op) :
    ∃ fn, Link r h op fn ∧ ∀ recv args final out,
      Runs dispatch h (publicCall r op recv args) final out ↔
        ArrayPublic.observe r fn (operation dispatch r op recv args) h final out := by
  obtain ⟨fn,link⟩ := entry ins op
  exact ⟨fn,link,fun _ _ _ _ => observed ins link⟩

end Ecma262.Runtime.PromiseStatics
