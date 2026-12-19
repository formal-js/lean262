module

public import Ecma262.Runtime.TypedConstructors
public import Ecma262.Runtime.ArrayPublic

@[expose] public section

namespace Ecma262.Runtime.TypedPublic
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def Link (r : Realm) (h : Heap) (label : JSString) (arity : Nat) (code : Builtin) (fn : ObjectId) :=
  own h r.typedArrayProto (.str label) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn code label arity false

def publicCall (r : Realm) (name : JSString) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.typedArrayProto (.str name)) recv args

variable {r initial : Realm} {h final : Heap} {code : Builtin} {op : TypedMethod}
  {fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {name : JSString} {arity : Nat} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem lookup (ins : Abstract r h) (link : Link r h name arity code fn) :
    TemplateAudit.Exact dispatch h (get r.typedArrayProto (.str name)) h (.object fn) := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
  have desc := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  apply ProxyAudit.exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]

theorem observed (ins : Abstract r h) (link : Link r h name arity code fn)
    (body : run dispatch (builtinCall r fn code recv args opts) = sem) :
    Runs dispatch h (publicCall r name recv args) final out ↔
      ArrayPublic.observe r fn sem h final out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) ins link
  change Runs _ _ (Program.bind (get r.typedArrayProto (.str name)) (fun v => call v recv args)) _ _ ↔ _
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

theorem all_methods (ins : Abstract r h) (listed : (name,arity,op) ∈ typedMethods)
    (body : run dispatch (typedMethod r op recv args) = sem) :
    ∃ fn, Link r h name arity (.typedMethod op) fn ∧
      ∀ final out, Runs dispatch h (publicCall r name recv args) final out ↔
        ArrayPublic.observe r fn sem h final out := by
  obtain ⟨fn,prop,entry⟩ := ins.methods _ listed
  have link : Link r h name arity (.typedMethod op) fn := ⟨prop,entry⟩
  exact ⟨fn,link,fun _ _ => observed ins link body⟩

end Ecma262.Runtime.TypedPublic
