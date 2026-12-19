module

public import Ecma262.Runtime.CallableAudit.RevoBody

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Revocation
open Invariants InvariantAudit InvariantAudit.Inherited Nested Traps
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy
variable {rev : ObjectId} {rc pc : Cell} {owner : Realm} {args : List Value}
    {recv : Value} {q : Attempt α} {ans : Outcome α}

structure Route (δ : Dispatch) (r : Realm) (h : Heap) (p t u rev fn : ObjectId)
    (q : Attempt α) : Prop where
  active : Active h p t u
  selected : Exact δ h (getMethod (current h r) (.object u) q.name) h (some fn)
  callback : Callback δ h p t u rev fn

theorem Route.data {w e b : Bool} {handler : Cell} (active : Active h p t u)
    (found : h.objects u = some handler) (plain : handler.flavor = .ordinary)
    (bare : handler.typedArray = none)
    (own : handler.base.own q.name = some ⟨.data (.object fn) w,e,b⟩)
    (cb : Callback D h p t u rev fn) : Route D r h p t u rev fn q := by
  obtain ⟨_,live,yes⟩ := cb.active _ rfl
  exact ⟨active,ProxyAudit.plain_method found plain bare own live yes _,cb⟩

/-- ValidateNonRevokedProxy precedes the trap call. The checks for
Get, Set, HasProperty and Delete all refer to the saved target and its
post-call properties. No second proxy validation is performed. -/
theorem raw_iff (route : Route D r h p t u rev fn q) (found : h.objects t = some c)
    (kind : Callable.Kind opts c) :
    Runs D h (invoke p q.method) f ans ↔
      ∃ result z, Runs D h (applyTrap fn t u q) f result ∧ f.objects t = some z ∧
        ans = q.finish (current h r) z.base result := by
  let a : Proxy.Trap := ⟨current h r,t,u,fn⟩
  have action : ∀ f result, Runs D h (a.run q.arguments) f result ↔
      Runs D h (applyTrap fn t u q) f result := fun _ _ => call_invoke route.callback.active
  have post : ∀ f result, Runs D h (applyTrap fn t u q) f result →
      ∃ z, f.objects t = some z ∧ Callable.Kind opts z ∧ Preserves c.base z.base :=
    fun _ _ run => (route.callback.invokes _ _ _ _ run).1.target found kind
  rw [route.active.chosen q.row route.selected,Attempt.split_action,Conventions.question_iff]
  constructor
  · rintro (⟨mid,x,trap,checked⟩|⟨err,trap,rfl⟩)
    · have ran := (action _ _).mp trap
      obtain ⟨_,last,now,_⟩ := post _ _ ran
      obtain ⟨rfl,eq⟩ := (q.after_iff x (.of_kind last now)).mp checked
      exact ⟨_,_,ran,last,eq⟩
    have ran := (action _ _).mp trap
    obtain ⟨_,last,_⟩ := post _ _ ran
    exact ⟨_,_,ran,last,rfl⟩
  rintro ⟨result,z,ran,last,rfl⟩
  obtain ⟨_,endTarget,now,_⟩ := post _ _ ran
  cases Option.some.inj (endTarget.symm.trans last)
  cases result with
  | ok v =>
    exact .inl ⟨_,_,(action _ _).mpr ran,(q.after_iff v (.of_kind endTarget now)).mpr ⟨rfl,rfl⟩⟩
  | error => exact .inr ⟨_,(action _ _).mpr ran,rfl⟩

theorem direct_iff (route : Route D r h p t u rev rev q) (found : h.objects t = some c)
    (kind : Callable.Kind opts c) (armed : Armed h p t u rev pc rc) :
    Runs D h (invoke p q.method) f ans ↔
      f = ProxyAudit.cleared h rev p rc pc ∧ ans = q.finish (current h r) c.base (.ok .undefined) := by
  have called : Exact D h (applyTrap rev t u q) (ProxyAudit.cleared h rev p rc pc) .undefined :=
    fun _ _ => (call_invoke route.callback.active).symm.trans (armed.run (.refl _) _ _)
  have saved : (ProxyAudit.cleared h rev p rc pc).objects t = some c := by
    obtain ⟨_,_,_,rest⟩ := ProxyAudit.after_clear h rc pc armed.ne armed.pair
    refine (rest t ?_ ?_).trans found
    · intro same
      have eq := armed.revoke;rw [← same,found] at eq;cases eq
      have bad := armed.slot
      cases kind with
      | plain ok => rw [ok.flavor] at bad;contradiction
      | function tag => rw [tag] at bad;contradiction
    intro same
    have eq := armed.proxy;rw [← same,found] at eq;cases eq
    have bad := armed.pair
    cases kind with
    | plain ok => rw [ok.flavor] at bad;contradiction
    | function tag => rw [tag] at bad;contradiction
  rw [raw_iff route found kind]
  constructor
  · rintro ⟨_,_,run,hit,rfl⟩
    obtain ⟨rfl,rfl⟩ := (called _ _).mp run
    cases Option.some.inj (saved.symm.trans hit)
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,called.run,saved,rfl⟩


/-- A check failure allocates a TypeError in the caller's realm. If
the callback itself threw, the same throw and heap propagate. In both
cases its revocation and any subsequent mutations remain in effect. -/
theorem delivered (route : Route D r h p t u rev fn q) (found : h.objects t = some c)
    (kind : Callable.Kind opts c) (exec : realized r D ⟨h,f,.answer p q.method ans⟩) :
    Effect h f p t u rev ∧
      ∃ z, f.objects t = some z ∧ Preserves c.base z.base ∧ Accepted z.base q ans := by
  have raw : ∀ mid result, Runs D h (invoke p q.method) mid result →
      Effect h mid p t u rev ∧ ∃ z, mid.objects t = some z ∧ Preserves c.base z.base ∧
        (Accepted z.base q result ∨ result = .error (.fault .typeError)) := by
    intro mid result run
    obtain ⟨answer,z,called,last,rfl⟩ := (raw_iff route found kind).mp run
    obtain ⟨eff,pub⟩ := route.callback.invokes _ _ _ _ called
    obtain ⟨_,hit,_,pres⟩ := eff.target found kind
    cases Option.some.inj (hit.symm.trans last)
    refine ⟨eff,_,hit,pres,?_⟩
    cases answer with
    | error why => cases why <;> first | contradiction | exact .inl True.intro
    | ok =>
      simp only [Attempt.finish]
      split
      · exact .inl (by assumption)
      exact .inr rfl
  have exposed : Runs D h (exposeThrow (current h r) (invoke p q.method)) f ans := exec.1.2.2
  cases ans with
  | ok =>
    obtain ⟨step,z,last,pres,ok|bad⟩ := raw _ _ (BufferConstructors.exposed_ok.mp exposed)
    · exact ⟨step,z,last,pres,ok⟩
    contradiction
  | error why =>
    obtain ⟨mid,err,run,showing⟩ := CollectionAbrupt.expose_error.mp exposed
    obtain ⟨step,z,last,pres,ok⟩ := raw _ _ run
    cases err with
    | returned => rcases ok with impossible|bad;exact impossible.elim;cases bad
    | thrown => obtain ⟨rfl,rfl⟩ := showing;exact ⟨step,z,last,pres,True.intro⟩
    | fault kind =>
      obtain ⟨o,free,rfl,rfl⟩ := showing
      have extra := Callable.Extends.alloc free (errorCell ((current h r).errorProto (.native kind)))
      exact ⟨step.later ⟨.grow extra (fun _ _ hit => hit),rfl⟩,z,extra _ _ last,pres,True.intro⟩

end Ecma262.Runtime.CallableAudit.Revocation
