module

public import Ecma262.Runtime.CallableAudit.Action

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

variable {q : Attempt α} {out : Outcome α} {b : Ordinary} {a : Property}

theorem invariant (tracked : Records history b) (old : (k,a) ∈ history.stable)
    {x : α} (yes : q.allowed b x = true) : respectsProperty k a q.method x = true := by
  obtain ⟨fixed,now,own,compat⟩ := tracked.stable _ _ old
  have frozen := locked fixed compat
  cases q with
  | has j =>
    by_cases same : j = k
    · subst j
      simpa [Attempt.method,respectsProperty] using
        (show x = true by simpa [Attempt.allowed,Attempt.hidden,own,frozen.1] using yes)
    simp [Attempt.method,respectsProperty,same]
  | delete j =>
    by_cases same : j = k
    · subst j
      have no : x = false := by simpa [Attempt.allowed,Attempt.hidden,own,frozen.1] using yes
      simp [Attempt.method,respectsProperty,no]
    simp [Attempt.method,respectsProperty,same]
  | get j recv =>
    by_cases same : j = k
    · subst j
      rcases frozen.2 with ⟨v,data⟩|rfl
      · rcases a with ⟨_,_,_|_⟩ <;> cases data <;> simp [Attempt.method,respectsProperty,Proxy.validGet]
      simpa [Attempt.allowed,Attempt.method,respectsProperty,own] using yes
    simp [Attempt.method,respectsProperty,same]
  | set j val recv =>
    by_cases same : j = k
    · subst j
      rcases frozen.2 with ⟨v,data⟩|rfl
      · rcases a with ⟨_,_,_|_⟩ <;> cases data <;> simp [Attempt.method,respectsProperty,Proxy.validSet]
      simpa [Attempt.allowed,Attempt.method,respectsProperty,own] using yes
    simp [Attempt.method,respectsProperty,same]

theorem Accepted.accepts (ok : Accepted b q out) (known : Records history b) :
    history.accepts q.method out = true := by
  cases out with
  | ok x =>
    have normal : history.normalOK q.method x = true := by cases q <;> rfl
    have ess : essential q.method = true := by cases q <;> rfl
    simp only [Invariants.History.accepts,normal,ess,Bool.true_and,List.all_eq_true]
    rintro ⟨j,desc⟩ old
    exact invariant known old ok
  | error err =>
    cases err <;> first | contradiction | cases q <;> rfl

structure Remember (seen : Ledger) (p : ObjectId) (c : Cell) : Prop where
  atTarget : Records (seen p) c.base
  alone : ∀ i, (seen i).closed = true → i = p

structure Progress (δ : Dispatch) (seen : Ledger) (p : ObjectId) (c z : Cell)
    (step : Invocation) : Prop where
  change : Restored step.before step.after
  keeps : Preserves c.base z.base
  accept : accepts seen step.event = true
  suggest : suggested seen step.event = true
  bound : boundary δ seen step
  next : Remember (advance seen step.event) p z
  missing : ∀ k, c.base.own k = none → missingOK p k step.event

theorem skip (q : Attempt α) (out : Outcome α) :
    advance seen (.answer p q.method out) = seen := by
  cases out with
  | error => rfl
  | ok =>
    funext target
    simp only [advance]
    split
    · subst target;cases q <;> rfl
    rfl

theorem step (link : Link opts h p t u c) (hook : Hook opts h u q fn)
    (known : Remember seen p c)
    (run : realized r D ⟨h,f,.answer p q.method out⟩) :
    ∃ z, Link opts f p t u z ∧ Progress D seen p c z ⟨h,f,.answer p q.method out⟩ := by
  obtain ⟨stable,z,after,keeps,ok⟩ := approved link hook run
  obtain ⟨_,⟨obj,live,has⟩,_⟩ := run.1
  have stored := known.atTarget.move keeps
  refine ⟨z,after,stable,keeps,ok.accepts stored,?_,⟨⟨_,live,has,link.calls _ live⟩,?_⟩,?_,?_⟩
  · cases q <;> cases out <;> rfl
  · cases out with
    | ok => cases q <;> exact ⟨True.intro,fun _ => True.intro⟩
    | error err => cases err <;> first | contradiction | trivial
  · change Remember (advance seen (.answer p q.method out)) p z
    rw [skip];exact ⟨stored,known.alone⟩
  intro j _
  cases q <;> cases out <;> trivial

end Ecma262.Runtime.CallableAudit.Traps
