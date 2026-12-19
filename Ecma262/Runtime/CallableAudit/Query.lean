module

public import Ecma262.Runtime.CallableAudit.Ledger

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Traps
open Invariants InvariantAudit InvariantAudit.Inherited Nested
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy

inductive Query : {α : Type} → Method α → Prop where
  | own (k : Key) : Query (.own k)
  | keys : Query .ownKeys
  | proto : Query .getProto
  | extensible : Query .extensible

variable {m : Method α} {out : Outcome α}

theorem Query.result (query : Query m) (link : Link opts h p t u c) :
    ∃ x, Exact D h (invoke p m) h x ∧ Answer h h t c m x ∧ closedResult D h h p m x := by
  have target : OrdinaryAt D h t c := .of_kind link.found link.kind
  cases query with
  | own k => exact ⟨_,link.own k,⟨rfl,rfl⟩,True.intro⟩
  | keys =>
    refine ⟨c.base.ownPropertyKeys,?_,⟨rfl,rfl⟩,fun k => link.observable k⟩
    intro f out
    rw [link.forward (a := Proxy.ownKeys) rfl (.inr (.inr (.inl rfl))),
      StringInstances.invoke_iff target.live (p := .done c.base.ownPropertyKeys)
        (target.methods .ownKeys True.intro)]
    exact ArrayInstances.done_iff
  | proto =>
    refine ⟨c.base.prototype,?_,⟨rfl,rfl⟩,True.intro⟩
    intro f out
    rw [link.forward (a := Proxy.getProto) rfl (.inr (.inr (.inr rfl)))]
    exact target.parent _ _
  | extensible =>
    refine ⟨c.base.extensible,?_,⟨rfl,rfl⟩,True.intro⟩
    intro f out
    rw [link.forward (a := Proxy.extensible) rfl (.inr (.inl rfl))]
    exact Attempt.extensible target _ _

theorem Query.step (query : Query m) (link : Link opts h p t u c)
    (known : Remember seen p c) (run : realized r D ⟨h,f,.answer p m out⟩) :
    ∃ z, Link opts f p t u z ∧ Progress D seen p c z ⟨h,f,.answer p m out⟩ := by
  obtain ⟨x,exactly,answer,closed⟩ := query.result (r := r) (host := host) (policy := policy) link
  obtain ⟨ess,⟨obj,live,has⟩,exec⟩ := run.1
  have same : f = h ∧ out = .ok x := by
    cases out with
    | ok => exact (exactly _ _).mp (BufferConstructors.exposed_ok.mp exec)
    | error =>
      obtain ⟨_,_,raw,_⟩ := CollectionAbrupt.expose_error.mp exec
      cases ((exactly _ _).mp raw).2
  obtain ⟨rfl,rfl⟩ := same
  refine ⟨c,link,.refl _,.refl _,classified known.atTarget ess answer,
    follows_suggestion (h := f) (h' := f) seen (o := p) known.atTarget ?_,
    ⟨⟨_,live,has,link.calls _ live⟩,Inherited.normal_result link.full answer,fun _ => closed⟩,
    ⟨?_,?_⟩,?_⟩
  · cases query <;> exact answer
  · simp only [advance,↓reduceIte]
    exact known.atTarget.learn answer link.found link.found (.refl _)
  · intro i eq
    by_cases ne : i = p
    · exact ne
    exact known.alone _ (by simpa [advance,ne] using eq)
  intro j miss
  cases query with
  | own k => intro _ same;subst k;exact answer.2.trans miss
  | keys => intro _;rw [answer.2,ordinaryKeysDomain,miss];simp
  | proto | extensible => trivial

end Ecma262.Runtime.CallableAudit.Traps
