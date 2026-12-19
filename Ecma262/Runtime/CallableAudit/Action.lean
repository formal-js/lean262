module

public import Ecma262.Runtime.CallableAudit.Link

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
  {seen : Ledger} {history : History}
local notation "D" => engine r opts host policy

variable {q : Attempt α} {out : Outcome α}

def applyTrap (fn t u : ObjectId) (q : Attempt α) :=
  invoke fn (.call (.object u) (.object t :: q.arguments))

/-- Exact call and validation for active traps. The target descriptor
is taken from the heap in which the trap returns. Failure of validation
does not undo the call's effects. The raw fault is exposed separately. -/
theorem action_iff (link : Link opts h p t u c) (hook : Hook opts h u q fn) :
    Runs D h (invoke p q.method) f out ↔
      ∃ result z, Runs D h (applyTrap fn t u q) f result ∧
        Link opts f p t u z ∧ out = q.finish (current h r) z.base result := by
  let a : Proxy.Trap := ⟨current h r,t,u,fn⟩
  have active := (hook.1.sound (r := r) (host := host) (policy := policy) h (.refl _)).1
  have call : ∀ f result, Runs D h (a.run q.arguments) f result ↔
      Runs D h (applyTrap fn t u q) f result := fun _ _ => call_invoke active
  rw [link.active.chosen q.row (hook.selected link),Attempt.split_action,Conventions.question_iff]
  constructor
  · rintro (⟨mid,x,trap,checked⟩ | ⟨err,trap,rfl⟩)
    · have ran := (call _ _).mp trap
      obtain ⟨step,_⟩ := hook.1.call (recv := .object u) (args := .object t :: q.arguments) ran
      obtain ⟨_,last,_⟩ := link.later step.toMove
      obtain ⟨rfl,eq⟩ := (q.after_iff x (.of_kind last.found last.kind)).mp checked
      exact ⟨_,_,ran,last,eq⟩
    have ran := (call _ _).mp trap
    obtain ⟨step,_⟩ := hook.1.call (recv := .object u) (args := .object t :: q.arguments) ran
    obtain ⟨_,last,_⟩ := link.later step.toMove
    exact ⟨_,_,ran,last,rfl⟩
  rintro ⟨ans,z,ran,last,rfl⟩
  cases ans with
  | ok v =>
    exact .inl ⟨_,_,(call _ _).mpr ran,(q.after_iff v (.of_kind last.found last.kind)).mpr ⟨rfl,rfl⟩⟩
  | error => exact .inr ⟨_,(call _ _).mpr ran,rfl⟩

def Accepted (base : Ordinary) (q : Attempt α) : Outcome α → Prop
  | .ok result => q.allowed base result = true
  | .error (.thrown _) => True
  | _ => False

theorem approved (link : Link opts h p t u c) (hook : Hook opts h u q fn)
    (exec : realized r D ⟨h,f,.answer p q.method out⟩) :
    Restored h f ∧ ∃ z, Link opts f p t u z ∧ Preserves c.base z.base ∧ Accepted z.base q out := by
  have raw : ∀ mid result, Runs D h (invoke p q.method) mid result →
      Restored h mid ∧ ∃ z, Link opts mid p t u z ∧ Preserves c.base z.base ∧
        (Accepted z.base q result ∨ result = .error (.fault .typeError)) := by
    intro mid result run
    obtain ⟨ans,z,call,last,rfl⟩ := (action_iff link hook).mp run
    obtain ⟨move,pub,_⟩ := hook.1.call (recv := .object u) (args := .object t :: q.arguments) call
    obtain ⟨_,next,pres⟩ := link.later move.toMove
    cases Option.some.inj (next.found.symm.trans last.found)
    refine ⟨move,_,next,pres,?_⟩
    cases ans with
    | error why => cases why <;> first | contradiction | exact .inl True.intro
    | ok v =>
      simp only [Attempt.finish]
      split
      · exact .inl (by assumption)
      exact .inr rfl
  have exposed : Runs D h (exposeThrow (current h r) (invoke p q.method)) f out := exec.1.2.2
  cases out with
  | ok v =>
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
      have extra : Restored mid (mid.set o (errorCell ((current h r).errorProto (.native kind)))) :=
        ⟨.grow (.alloc free _) (fun _ _ hit => hit),rfl⟩
      obtain ⟨_,again,more⟩ := last.later extra.toMove
      exact ⟨step.trans extra,_,again,pres.trans more,True.intro⟩

end Ecma262.Runtime.CallableAudit.Traps
