module

public import Ecma262.Runtime.Tail.Resources.MixedArguments

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open InvariantAudit
open Lexical (Arrow atStack short target Fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn it : ObjectId} {id : EnvId}
  {a : Arrow opts} {recv : Value} {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

/-- The outer strict binding can contain any ECMAScript value. In particular a primitive
receiver is preserved and null / undefined are not replaced by the global object. -/
structure Captured (h : Heap) (fn : ObjectId) (a : Arrow opts) (recv : Value) : Prop where
  active : ∃ c, h.objects fn = some c ∧ c.flavor = .function a.slots ∧
    c.realm = some a.home ∧ c.callable = true
  returns : a.tail = false
  outer : ∃ e, h.envs a.slots.scope = some (.function e) ∧ e.thisBinding = .initialized recv

theorem Captured.lookup (b : Captured h fn a recv) (fresh : Fresh h id it) :
    let start := a.ready h fn id it
    Exact δ start resolveThisBinding start recv := by
  intro start
  obtain ⟨outer,outside,bound⟩ := b.outer
  have diff : a.slots.scope ≠ id := by rintro eq;rw [eq,fresh.1] at outside;contradiction
  have here : start.envs id =
      some (.function (.create fn (a.slots.thisMode == .lexical) a.slots.scope none)) :=
    EnvironmentRecords.at_store
  have last : start.envs a.slots.scope = some (.function outer) :=
    (EnvironmentRecords.elsewhere diff).trans outside
  have path : EnvironmentRecords.Receiver start id a.slots.scope (.function outer) := by
    refine .skip here ?_ rfl (.here last ?_)
    · rw [a.shape.lexical];rfl
    simp [Environment.hasThis,FunctionEnv.hasThis,bound]
  have value : getThisBinding (.function outer) = Program.done recv := by
    simp [getThisBinding,FunctionEnv.getThis,FunctionEnv.hasThis,bound,Program.fromResult]
  intro after out
  rw [EnvironmentRecords.resolve_this_iff]
  constructor
  · rintro ⟨j,t,⟨ctx,eid,stack,lex,chain⟩,run⟩
    change some (Callable.context a.home fn a.slots id) = some ctx at stack
    cases stack
    change some id = some eid at lex
    cases lex
    obtain ⟨rfl,rfl⟩ := path.unique chain
    rw [value] at run
    exact ArrayInstances.done_iff.mp run
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,⟨_,_,rfl,rfl,path⟩,by rw [value];exact .done⟩

theorem Captured.called (b : Captured h fn a recv) :
    Runs machine h (target fn) f out ↔
      ∃ id it, Fresh h id it ∧ f = atStack (a.ready h fn id it) h.contexts ∧
        out = .ok recv := by
  obtain ⟨c,live,tag,realm,_⟩ := b.active
  rw [Lexical.target,CallableAudit.invoked a.shape live tag realm a.compiled,
    CallableAudit.ExecutesBody,b.returns,Lexical.finish_return]
  constructor
  · rintro ⟨id,it,m,e,i,g,work,eq⟩
    have lookup := b.lookup (δ := machine) ⟨e,i,g⟩
    have pub : ∀ {u res}, Runs machine (a.ready h fn id it) resolveThisBinding u res →
        Effects.PublishedResult res := by
      intro u res exec
      obtain ⟨rfl,rfl⟩ := (lookup _ _).mp exec
      intro _ no; cases no
    obtain ⟨rfl,rfl⟩ := (lookup _ _).mp ((Effects.expose_iff pub).mp work)
    exact ⟨id,it,⟨e,i,g⟩,eq,rfl⟩
  · rintro ⟨id,it,free,rfl,rfl⟩
    exact ⟨id,it,_,free.1,free.2.1,free.2.2,(b.lookup free).run.expose_normal _,rfl⟩

theorem Captured.trimmed (b : Captured h fn a recv) : Captured (short h) fn a recv :=
  ⟨b.active,b.returns,b.outer⟩

/-- Keep at most the inherited ScriptOrModule marker beneath the new frame. -/
def compact (fn : ObjectId) : Program Value := do
  let saved ← Program.issue .contexts
  Program.issue (.replaceContexts (inheritedFrame saved))
  let result ← (target fn).capture
  Program.issue (.replaceContexts saved)
  Program.endWith result

theorem compact_iff :
    Runs δ h (compact fn) f out ↔
      ∃ m, Runs δ (short h) (target fn) m out ∧ f = atStack m h.contexts := by
  have read : Exact δ h (Program.issue .contexts) h h.contexts := by
    intro last result
    exact ⟨EnvironmentRecords.issued,by rintro ⟨rfl,rfl⟩;exact .step .contexts .done⟩
  have trim : Exact δ h (Program.issue (.replaceContexts (inheritedFrame h.contexts)))
      (short h) () := by
    intro last result
    constructor
    · intro run
      cases run with
      | step c done => obtain ⟨rfl,rfl⟩ := HostLayer.startup c;cases done;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .step .replaceContexts .done
  simp only [compact,Bind.bind,ProxyAudit.exact_bind read,ProxyAudit.exact_bind trim,ZipAudit.inspect_iff]
  constructor
  · rintro ⟨m,res,seq,restore⟩
    cases restore with
    | step c k => obtain ⟨rfl,rfl⟩ := HostLayer.startup c;cases k;exact ⟨m,seq,rfl⟩
  · rintro ⟨m,seq,rfl⟩
    exact ⟨m,out,seq,.step .replaceContexts .done⟩

theorem Captured.equivalent (b : Captured h fn a recv) :
    Runs machine h (target fn) f out ↔ Runs machine h (compact fn) f out := by
  rw [b.called,compact_iff]
  simp only [b.trimmed.called]
  have swap (id it) :
      atStack (a.ready (short h) fn id it) h.contexts =
      atStack (a.ready h fn id it) h.contexts := Lexical.swap h h.contexts _ _ _ _ _
  constructor
  · rintro ⟨id,it,free,rfl,rfl⟩
    exact ⟨_,⟨id,it,free,rfl,rfl⟩,(swap id it).symm⟩
  · rintro ⟨_,⟨id,it,free,rfl,rfl⟩,rfl⟩
    exact ⟨id,it,free,swap id it,rfl⟩

end Ecma262.Runtime.Tail.Resources.Mixed
