module

public import Ecma262.Runtime.ObjectLegacy.Lookup
public import Ecma262.Runtime.OptionalFeatures.Methods
public import Ecma262.Runtime.ObjectPublic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLegacy
open ReferenceRecords Conformance OptionalFeatures
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {δ : Dispatch} {r : Realm} {h z : Heap} {recv : Value} {args : List Value}
  {p : Profile} {api : Option LocaleAPI} {fn : ObjectId} {name : JSString}

inductive Action where
  | define (getter : Bool)
  | lookup (getter : Bool)
  deriving DecidableEq

def Action.method : Action → ObjectProtoMethod
  | .define true => .defineGetter
  | .define false => .defineSetter
  | .lookup true => .lookupGetter
  | .lookup false => .lookupSetter

def Action.op (a : Action) := ObjectPublic.Op.proto a.method

theorem listed (a : Action) : (a.op.label,a.op.arity,a.method) ∈ legacyMethods := by
  cases a <;> rename_i getter <;> cases getter <;> decide +kernel

def perform (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) : Action → Effect Value
  | .define getter => define δ r getter recv (argument args 0) (argument args 1)
  | .lookup getter => lookup δ r getter recv (argument args 0)

theorem algorithm (a : Action) :
    run δ (objectProtoMethod r a.method recv args) = perform δ r recv args a := by
  cases a with
  | define getter => cases getter <;> exact run_define
  | lookup getter => cases getter <;> exact run_lookup

/-- A MethodAt invocation may run under any semantics-preserving
extension. User throws are retained. A pending fault is published as
a fresh native error before the original context stack is restored. -/
theorem observed {a : Action} (live : Invokes δ r h fn a.method) :
    Runs δ h (call (.object fn) recv args) z out ↔
      ArrayPublic.observe r fn (perform δ r recv args a) h z out := by
  rw [live,GlobalAudit.restored,← algorithm]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,WeakConstructors.enter,
      WeakConstructors.active,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,WeakConstructors.enter,
      WeakConstructors.active,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

def Ready (δ : Dispatch) (r : Realm) (h : Heap) (a : Action) :=
  ∃ fn, hasOwn h r.objectProto a.op.label (some ⟨.data (.object fn) true,false,true⟩) ∧
    installedFunction r h fn (.objectProto a.method) a.op.label a.op.arity ∧
    ∀ recv args z out, Runs δ h (call (.object fn) recv args) z out ↔
      ArrayPublic.observe r fn (perform δ r recv args a) h z out

theorem ready {a : Action} (present : MethodAt δ r h a.op.label a.op.arity a.method) :
    Ready δ r h a := by
  obtain ⟨f,desc,installed,execute⟩ := present
  exact ⟨f,desc,installed,fun _ _ _ _ => observed (a := a) execute⟩

/-- This optional group has one choice for all four methods. Observing
any member is equivalent to availability of all four algorithms. -/
theorem collective (sem : preservesSemantics p δ api) (ok : OptionalProperties p h) (a : Action) :
    Present h p.realm.objectProto a.op.label ↔ ∀ act, Ready δ p.realm h act := by
  constructor
  · intro seen act
    exact ready ((OptionalFeatures.collective sem ok (listed a)).mp seen _ _ _ (listed act))
  · intro group
    obtain ⟨_,desc,_⟩ := group a
    exact ⟨_,desc⟩

theorem selected (sem : preservesSemantics p δ api) (ok : OptionalProperties p h) (a : Action) :
    Ready δ p.realm h a ↔ enabled p .accessors = true := by
  have iff := (observable ok).2.1 _ _ _ (listed a)
  constructor
  · rintro ⟨_,desc,_⟩; exact iff.mp ⟨_,desc⟩
  · intro yes; exact (collective sem ok a).mp (iff.mpr yes) a

private theorem exact_read (sem : preservesSemantics p δ api)
    (ins : ObjectPublic.Installed p.realm h)
    (desc : hasOwn h p.realm.objectProto name (some ⟨.data (.object fn) true,false,true⟩)) :
    TemplateAudit.Exact δ h (get p.realm.objectProto (.str name)) h (.object fn) := by
  obtain ⟨c,found,tag,plain⟩ := ins.prototype
  obtain ⟨_,live,own⟩ := desc
  cases found.symm.trans live
  have read : TemplateAudit.Exact (p.dispatchFor api) h
      (invoke p.realm.objectProto (.own (.str name))) h (some ⟨.data (.object fn) true,false,true⟩) := by
    intro last out
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.data (.object fn) true,false,true⟩)) (by
      cases api <;> simp [Profile.dispatchFor,Profile.dispatch,ecmaDispatch,runtimeDispatch,tag,
        plain,objectDispatch,immutableBody,ordinaryBody,own])]
    exact ArrayInstances.done_iff
  intro last out
  rw [sem,get,StringInstances.invoke_iff found
    (p := ordinaryGet p.realm.objectProto (.str name) (.object p.realm.objectProto)) (by
      cases api <;> simp [Profile.dispatchFor,Profile.dispatch,ecmaDispatch,runtimeDispatch,tag,
        plain,objectDispatch,immutableBody,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind read]
  exact ArrayInstances.done_iff

theorem installed (sem : preservesSemantics p δ api) (ins : ObjectPublic.Installed p.realm h)
    (ok : OptionalProperties p h) (on : enabled p .accessors = true) (a : Action) :
    ∃ fn, hasOwn h p.realm.objectProto a.op.label (some ⟨.data (.object fn) true,false,true⟩) ∧
      installedFunction p.realm h fn (.objectProto a.method) a.op.label a.op.arity ∧
      ∀ recv args z out, Runs δ h (ObjectPublic.publicCall p.realm a.op recv args) z out ↔
        ArrayPublic.observe p.realm fn (perform δ p.realm recv args a) h z out := by
  obtain ⟨f,desc,live,go⟩ := (selected sem ok a).mpr on
  refine ⟨f,desc,live,?_⟩
  intro recv args z out
  change Runs δ h (Program.bind (get p.realm.objectProto (.str a.op.label))
    (fun v => call v recv args)) z out ↔ _
  rw [ProxyAudit.exact_bind (exact_read sem ins desc),go]

end Ecma262.Runtime.ObjectLegacy
