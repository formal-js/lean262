module

public import Ecma262.Runtime.CallableAudit.Query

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

/-- The requested operations have either a forwarding query route or
a frozen trap whose compiled body has a well-founded lookup plan in
the initial heap. This predicate ignores answers and intermediate heaps. -/
inductive Input (opts : ScriptSyntax.Options) (origin : Heap) (p u : ObjectId) : Observation → Prop
  | query {α : Type} {m : Method α} {x : Outcome α}
      (ask : Query m) : Input opts origin p u (.answer p m x)
  | hook {α : Type} {q : Attempt α} {fn : ObjectId} {x : Outcome α}
      (call : Hook opts origin u q fn) : Input opts origin p u (.answer p q.method x)

theorem progress {step : Invocation} (run : realized r D step)
    (link : Link opts step.before p t u c) (known : Remember seen p c)
    (prior : Move origin step.before) (input : Input opts origin p u step.event) :
    ∃ z, Link opts step.after p t u z ∧ Progress D seen p c z step := by
  rcases step with ⟨start,last,ev⟩
  change Input _ _ _ _ ev at input
  cases input with
  | query ask => exact ask.step link known run
  | hook call => exact Traps.step link (call.later prior) known run

structure Result (δ : Dispatch) (seen : Ledger) (p : ObjectId) (c : Cell)
    (h : Heap) (trace : List Invocation) (f : Heap) : Prop where
  check : respects δ seen trace
  recommendation : recommendationsFrom seen (trace.map Invocation.event) = true
  absent : persistentAbsence δ seen trace
  restored : Restored h f
  forward : ∀ item ∈ trace, ordinaryTransition item.before item.after
  earlier : ∀ k, c.base.extensible = false → c.base.own k = none →
    ∀ later ∈ trace, missingOK p k later.event

/-- ECMA-262 §6.1.7.3 across sequential Proxy operations. The
descriptor ledger refers to the target, but every boundary and
observable-absence obligation is on the exotic proxy itself. -/
theorem histories {trace : List Invocation} (run : Trace r D (fun _ => False) h trace f)
    (link : Link opts h p t u c) (known : Remember seen p c) (prior : Move origin h)
    (inputs : ∀ item ∈ trace, Input opts origin p u item.event) :
    Result D seen p c h trace f ∧ ∃ z, Link opts f p t u z ∧
      Remember ((trace.map Invocation.event).foldl advance seen) p z := by
  induction run generalizing c seen with
  | nil =>
    refine ⟨⟨⟨rfl,True.intro⟩,rfl,True.intro,.refl _,?_,?_⟩,_,link,known⟩ <;> simp
  | @cons step tail last exec _ ih =>
    obtain ⟨z,next,prog⟩ := progress (exec.resolve_right (fun no => no)) link known prior
      (inputs _ (.head _))
    obtain ⟨rest,final⟩ := ih next prog.next (prior.trans prog.change.toMove)
      (fun _ mem => inputs _ (.tail _ mem))
    have early : ∀ k, c.base.extensible = false → c.base.own k = none →
        ∀ later ∈ step :: tail, missingOK p k later.event := by
      intro k closed miss item mem
      rcases List.mem_cons.mp mem with rfl|sub
      · exact prog.missing _ miss
      obtain ⟨fixed,_,gone⟩ := prog.keeps.closed closed
      exact rest.earlier k fixed (gone _ miss) _ sub
    refine ⟨⟨⟨?_,prog.bound,rest.check.2⟩,?_,⟨?_,rest.absent⟩,prog.change.trans rest.restored,
      ?_,early⟩,final⟩
    · exact Bool.and_eq_true_iff.mpr ⟨prog.accept,rest.check.1⟩
    · exact Bool.and_eq_true_iff.mpr ⟨prog.suggest,rest.recommendation⟩
    · intro i k closed miss
      have eq := known.alone _ closed
      subst i
      exact early k (known.atTarget.closed closed) (link.absent miss)
    intro item mem
    rcases List.mem_cons.mp mem with rfl|sub
    · exact prog.change.change.forward
    exact rest.forward _ sub

theorem ecma_histories {trace : List Invocation} (run : Trace r D (fun _ => False) h trace f)
    (link : Link opts h p t u c) (inputs : ∀ item ∈ trace, Input opts h p u item.event) :
    Result D initial p c h trace f ∧ ∃ z, Link opts f p t u z ∧
      Remember ((trace.map Invocation.event).foldl advance initial) p z :=
  histories run link ⟨InvariantAudit.empty _,fun _ bad => by contradiction⟩ (.refl _) inputs

end Ecma262.Runtime.CallableAudit.Traps
