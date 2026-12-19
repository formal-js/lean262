module

public import Ecma262.Runtime.IteratorConstructors.Creation
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ObjectGrouping.Base
public import Ecma262.Runtime.ProxyAudit.Access

@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open StandardObjects ReferenceRecords
open IteratorConstructors (Installed Linked helper)
open WeakConstructors (enter wrap)
open CollectionAbrupt (expose_error)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h final : Heap} {fn : ObjectId} {args : List Value}
    {recv : Value} {m : IteratorConstructors.Method} {op : IteratorLazyMethod}
    {sem : Effect LazyState} {δ : Dispatch} {state : HelperState}
local notation "dispatch" => ecmaDispatch initial opts host policy

def suspend (r : Realm) (state : HelperState) : Effect Value := fun h final out =>
  ∃ o, h.objects o = none ∧ final = h.set o (helper r h state) ∧ out = .ok (.object o)

theorem run_helper :
    run δ (createIteratorHelper r state) = suspend r state := by
  funext h final out
  apply propext
  cases out with
  | ok v => simp only [run,IteratorConstructors.helper_iff,suspend,Except.ok.injEq]
  | error err =>
    constructor
    · intro proof
      cases proof with
      | step cmd tail =>
        obtain ⟨eq,out⟩ := EnvironmentRecords.evidence cmd
        cases eq; cases out
        change run δ (Program.bind (alloc (helper r h state))
          (fun id => .done (Value.object id))) h final (.error err) at tail
        rw [run_bind,run_alloc,followed_error] at tail
        rcases tail with ⟨_,_,_,eq⟩|⟨_,_,_,done⟩
        · contradiction
        · cases done
    · rintro ⟨_,_,_,eq⟩; contradiction

def publicCall (r : Realm) (m : IteratorConstructors.Method) (recv : Value) (args : List Value) :
    Program Value := do
  call (← get (m.site.target r) m.prop) recv args

theorem lookup (live : Installed r h) (link : Linked r h m fn) :
    TemplateAudit.Exact dispatch h (get (m.site.target r) m.prop) h (.object fn) := by
  have desc := link.descriptor
  by_cases ctor : m.site = .constructor
  · obtain ⟨c,found,_,tag,_⟩ := live.ctor.live
    rw [ctor] at desc ⊢
    simp only [own,IteratorConstructors.Site.target,found,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · obtain ⟨_,plain⟩ := live.plain ctor
    obtain ⟨c,found,flavor,typed,_⟩ := plain.live
    simp only [own,found,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,typed,ordinaryBody]

theorem observed {body : Effect Value} (live : Installed r h) (link : Linked r h m fn)
    (law : run dispatch (m.code.program r recv args) = body) :
    Runs dispatch h (publicCall r m recv args) final out ↔
      ArrayPublic.observe r fn body h final out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) live link
  simp only [publicCall,Bind.bind,ProxyAudit.exact_bind read,link.call_iff,wrap,GlobalAudit.restored]
  rw [← law]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem installed (live : Installed r h) (link : Linked r h m fn) (tag : m.code = .lazy op)
    (body : run dispatch (LazyFn.prepare r op recv args) = sem) :
    Runs dispatch h (publicCall r m recv args) final out ↔
      ArrayPublic.observe r fn (followed sem fun state => suspend r (.lazy state)) h final out := by
  apply observed live link
  rw [tag]
  simp only [IteratorConstructors.Code.program,iteratorLazy,Bind.bind,run_bind,body,run_helper]

end Ecma262.Runtime.IteratorTransformAudit
