module

public import Ecma262.Runtime.IteratorConstructors.Dispatch
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ProxyAudit.Access

@[expose] public section

namespace Ecma262.Runtime
open ReferenceRecords StandardObjects IteratorConstructors
open WeakConstructors (enter wrap)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {initial r : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {m : IteratorConstructors.Method}
    {fn o p : ObjectId} {k : Key} {recv : Value} {args : List Value}
    {out : Outcome Value} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem ArrayPublic.wrap_iff {body : Program Value} :
    Runs δ h (wrap r fn body) f out ↔ ArrayPublic.observe r fn (run δ body) h f out := by
  rw [wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

namespace IteratorPublic

theorem lookup (ins : Installed r h) (link : Linked r h m fn) (v : Value) :
    Exact dispatch h (invoke (m.site.target r) (.get m.prop v)) h (.object fn) := by
  have prop := link.descriptor
  by_cases eq : m.site = .constructor
  · obtain ⟨c,live,_,tag,_⟩ := ins.ctor.live
    simp only [own,eq,Site.target,live,Option.bind_some,Attributes.data] at prop ⊢
    apply ProxyAudit.exact_data live _ prop
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · obtain ⟨_,plain⟩ := ins.plain eq
    obtain ⟨c,live,tag,typed,_⟩ := plain.live
    simp only [own,live,Option.bind_some,Attributes.data] at prop
    apply ProxyAudit.exact_data live _ prop
    simp [ecmaDispatch,runtimeDispatch,tag,typed,objectDispatch,ordinaryBody]

/-- Every intermediate object performs ordinary lookup and has no own
property for this key. No restrictions on the rest of its properties. -/
inductive Path (h : Heap) (k : Key) (target : ObjectId) : ObjectId → Prop
  | here : Path h k target target
  | step {o p c} (live : h.objects o = some c) (tag : c.flavor = .ordinary)
      (typed : c.typedArray = none) (missing : c.base.own k = none)
      (parent : c.base.prototype = some p) (rest : Path h k target p) : Path h k target o

theorem Path.read (path : Path h k p o) (v : Value) :
    Runs dispatch h (invoke o (.get k v)) f out ↔
      Runs dispatch h (invoke p (.get k v)) f out := by
  induction path with
  | here => rfl
  | @step obj parent c live tag typed missing proto _ ih =>
    have ownRead : Exact dispatch h (invoke obj (.own k)) h none :=
      fun _ _ => (StringInstances.invoke_iff live (p := .done none) (by
        simp [ecmaDispatch,runtimeDispatch,tag,typed,objectDispatch,ordinaryBody,missing])).trans
          ArrayInstances.done_iff
    have getParent : Exact dispatch h (invoke obj .getProto) h (some parent) :=
      fun _ _ => (StringInstances.invoke_iff live (p := .done (some parent)) (by
        simp [ecmaDispatch,runtimeDispatch,tag,typed,objectDispatch,ordinaryBody,proto])).trans
          ArrayInstances.done_iff
    rw [StringInstances.invoke_iff live (p := ordinaryGet obj k v) (by
      simp [ecmaDispatch,runtimeDispatch,tag,typed,objectDispatch,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind ownRead,ProxyAudit.exact_bind getParent]
    exact ih

def publicCall (o : ObjectId) (k : Key) (recv : Value) (args : List Value) : Program Value := do
  call (← get o k) recv args

theorem observed (ins : Installed r h) (link : Linked r h m fn)
    (path : Path h m.prop (m.site.target r) o)
    (body : run dispatch (m.code.program r recv args) = sem) :
    Runs dispatch h (publicCall o m.prop recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  have read : Exact dispatch h (get o m.prop) h (.object fn) :=
    fun _ _ => (path.read (.object o)).trans (lookup ins link _ _ _)
  refine (ProxyAudit.exact_bind (k := fun v => call v recv args) read).trans ?_
  rw [link.call_iff,ArrayPublic.wrap_iff,body]

end IteratorPublic
end Ecma262.Runtime
