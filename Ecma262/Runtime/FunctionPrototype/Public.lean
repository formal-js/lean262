module

public import Ecma262.Runtime.FunctionPrototype.Installation
public import Ecma262.Runtime.ArrayPublic

@[expose] public section

namespace Ecma262.Runtime.FunctionPrototype
open StandardObjects ReferenceRecords WeakConstructors
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h f : Heap} {op : Op} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv : Value} {args : List Value} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def publicCall (r : Realm) (op : Op) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.functionProto (op.key r)) recv args

theorem lookup (ins : Installed r h) (link : Link r h op fn) :
    TemplateAudit.Exact dispatch h (get r.functionProto (op.key r)) h (.object fn) := by
  obtain ⟨c,found,flavor,_⟩ := ins.prototype
  have desc := link.1
  simp only [own,found,Option.bind_some,Op.field] at desc
  apply ProxyAudit.exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]

theorem observed (ins : Installed r h) (link : Link r h op fn)
    (body : run dispatch (builtinCall r fn op.code recv args opts) = sem) :
    Runs dispatch h (publicCall r op recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get r.functionProto (op.key r)) (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read,link.2.call_iff,wrap,GlobalAudit.restored,← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem installed (ins : Installed r h) (op : Op)
    (body : ∀ fn, run dispatch (builtinCall r fn op.code recv args opts) = sem) :
    ∃ fn, Link r h op fn ∧ ∀ f out, Runs dispatch h (publicCall r op recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  obtain ⟨fn,link⟩ := ins.methods op
  exact ⟨fn,link,fun _ _ => observed ins link (body fn)⟩

end Ecma262.Runtime.FunctionPrototype
