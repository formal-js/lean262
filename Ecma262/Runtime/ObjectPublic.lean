module

public import Ecma262.Runtime.ObjectPublic.Installation
public import Ecma262.Runtime.ArrayPublic

@[expose] public section

namespace Ecma262.Runtime.ObjectPublic
open StandardObjects ReferenceRecords WeakConstructors
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h f : Heap} {op : Op} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv : Value} {args : List Value} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def publicCall (r : Realm) (op : Op) (recv : Value) (args : List Value) : Program Value := do
  call (← get (op.holder r) (.str op.label)) recv args

theorem lookup (ins : Installed r h) (link : Link r h op fn) :
    TemplateAudit.Exact dispatch h (get (op.holder r) (.str op.label)) h (.object fn) := by
  have desc := link.1
  cases op with
  | ctor m =>
    obtain ⟨c,found,flavor⟩ := ins.constructor
    simp only [own,Op.holder,found,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  | proto m =>
    obtain ⟨c,found,flavor,typed⟩ := ins.prototype
    simp only [own,Op.holder,found,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,flavor,typed,objectDispatch,immutableBody,ordinaryBody]

def implementation (r : Realm) (op : Op) (recv : Value) (args : List Value) : Program Value :=
  match op with
  | .ctor m => objectMethod r m args
  | .proto m => objectProtoMethod r m recv args

theorem observed (ins : Installed r h) (link : Link r h op fn)
    (body : run dispatch (implementation r op recv args) = sem) :
    Runs dispatch h (publicCall r op recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get (op.holder r) (.str op.label)) (fun v => call v recv args)) _ _ ↔ _
  have eq : builtinCall r fn op.code recv args opts = implementation r op recv args := by
    cases op <;> rfl
  rw [ProxyAudit.exact_bind read,link.2.call_iff,wrap,GlobalAudit.restored,eq,← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem installed (ins : Installed r h) (op : Op) (req : op.required = true)
    (body : run dispatch (implementation r op recv args) = sem) :
    ∃ fn, Link r h op fn ∧ ∀ f out, Runs dispatch h (publicCall r op recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  obtain ⟨fn,link⟩ := ins.methods op req
  exact ⟨fn,link,fun _ _ => observed ins link body⟩

end Ecma262.Runtime.ObjectPublic
