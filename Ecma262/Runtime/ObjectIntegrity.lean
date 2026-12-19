module

public import Ecma262.Runtime.ObjectIntegrity.Views
public import Ecma262.Runtime.ProxyAudit.Routing

@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {r initial : Realm} {δ : Dispatch} {h z : Heap} {o : ObjectId} {c : Cell}
  {v recv : Value} {args : List Value} {e : Abrupt} {level : Level}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem public_primitive (ins : ObjectPublic.Installed r h) (act : Action)
    (recv : Value) (args : List Value) (non : (argument args 0).kind ≠ .object) :
    TemplateAudit.Exact dispatch h (ObjectPublic.publicCall r act.op recv args)
      h (act.primitive (argument args 0)) := by
  obtain ⟨fn,_,pub⟩ := installed (initial := initial) (opts := opts) (host := host) (policy := policy)
    ins act recv args
  have done : perform dispatch act (argument args 0) = success (act.primitive (argument args 0)) := by
    generalize argument args 0 = x at non ⊢
    cases x <;> first | rfl | exact False.elim (non rfl)
  intro last out
  rw [pub,done]
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,success,Except.ok.injEq]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,success]

/-- Even a previously frozen target does not make a revoked proxy
readable. Each of the six operations calls a guarded internal method
before any possible success on an object. -/
theorem revoked (found : h.objects o = some c) (tag : c.flavor = .proxy none)
    (plain : c.typedArray = none) (act : Action) :
    Runs dispatch h (act.program (.object o)) z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  have stop : ∀ m : Method Bool, Invariants.essential m = true →
      ∀ f answer, method dispatch o m h f answer ↔ f = h ∧ answer = .error (.fault .typeError) := by
    intro m has f answer
    rw [← run_invoke]
    exact ProxyAudit.post_iff found tag plain m has
  change run dispatch _ _ _ _ ↔ _
  rw [on_object]
  have p := stop .prevent rfl
  have q := stop .extensible rfl
  cases act <;> simp [onObject,enforce,report,setLevel,testLevel,followed,p,q,and_assoc,exists_and_left]

/-- After setting either integrity level, testing for that level
and testing for non-extensibility are exact even with accessor
properties and symbols. A second application leaves the heap unchanged. -/
theorem postconditions (use : Standard δ o c) (found : h.objects o = some c) (level : Level) :
    let final := target (.restrict level) h o c
    TemplateAudit.Exact δ h (ObjectFn.restrict level (.object o)) final (.object o) ∧
    TemplateAudit.Exact δ final (ObjectFn.test level (.object o)) final (.boolean true) ∧
    TemplateAudit.Exact δ final (ObjectFn.extensible (.object o)) final (.boolean false) ∧
    TemplateAudit.Exact δ final (ObjectFn.restrict level (.object o)) final (.object o) := by
  intro final
  have raw : ∀ {h : Heap} {c : Cell}, Standard δ o c → h.objects o = some c → ∀ act : Action,
      TemplateAudit.Exact δ h (act.program (.object o))
        (target act h o c) (response act o c) := by
    intro h c route live act last answer
    change run δ _ _ _ _ ↔ _
    rw [on_object]
    exact ordinary route live act last answer
  have live : final.objects o = some {c with base := result level c.base} := replace_at ..
  have post := raw (use.also _) live
  refine ⟨raw use found (.restrict level),?_,post .extensible,?_⟩
  · have ok := post (.test level)
    simp only [response,satisfies_result] at ok
    exact ok
  · have ok := post (.restrict level)
    simp only [target,idempotent (satisfies_result level c.base),replace_same live] at ok
    exact ok

/-- A frozen ordinary property can neither be deleted nor replaced
by any successful definition, even through a non-generic descriptor. -/
theorem immutable {a : Ordinary} {p : Property} {k : Key} (found : a.own k = some p)
    (d : Descriptor) :
    let frozen := result .frozen a
    frozen.delete k = (false,frozen) ∧
    (frozen.defineOwnProperty k d).2 = frozen := by
  intro frozen
  have live : frozen.own k = some (protect .frozen p) := by
    unfold frozen; rw [result_own,found]; rfl
  refine ⟨by rw [Ordinary.delete,live]; rfl,?_⟩
  rw [Ordinary.defineOwnProperty,live]
  split
  · rfl
  next q good =>
    have eq : q = protect .frozen p := by
      obtain ⟨f,en,cfg⟩ := p
      cases f with
      | data v => exact Descriptor.frozen_data _ _ v en _ good
      | accessor g s => exact Descriptor.frozen_accessor _ _ g s en _ good
    subst q
    exact ArrayInstances.put_same live

end Ecma262.Runtime.ObjectIntegrity
