module

public import Ecma262.Runtime.InvariantAudit.CallableAnswers

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

/-- An arbitrary mixture of calls, constructions and ordinary essential
methods. Obligations concern the real answer, including native errors
after promotion to JS exceptions. Changes preserve callable slots. -/
structure Conforms (opts : ScriptSyntax.Options) (P : ObjectId → Prop)
    (δ : Dispatch) (seen : Ledger) (h : Heap) (trace : List Invocation) (finish : Heap) : Prop where
  check : respects δ seen trace
  recommended : recommendationsFrom seen (trace.map Invocation.event) = true
  absent : persistentAbsence δ seen trace
  move : Move opts P h finish
  forward : ∀ step ∈ trace, ordinaryTransition step.before step.after
  earlier : ∀ i u k, h.objects i = some u → u.base.extensible = false → u.base.own k = none →
    ∀ later ∈ trace, missingOK i k later.event

theorem histories {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scoped P (engine r opts host sort) step)
    (zone : Zone opts P h) (ledger : Tracked P seen h) :
    Conforms opts P (engine r opts host sort) seen h trace f := by
  induction run generalizing seen with
  | nil =>
    refine ⟨⟨rfl,True.intro⟩,rfl,True.intro,.refl zone,?_,?_⟩ <;> simp
  | @cons step tail finish executed _ ih =>
    have first := checked step (executed.resolve_right id) (safe _ (.head _)) zone ledger
    have rest := ih (fun _ mem => safe _ (.tail _ mem)) first.move.next first.known
    have earlier : ∀ i u k, step.before.objects i = some u → u.base.extensible = false →
        u.base.own k = none → ∀ later ∈ step :: tail, missingOK i k later.event := by
      intro i u k live closed miss later mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact first.earlier i u k live closed miss
      obtain ⟨b,p,pr⟩ := first.move.existing _ _ live
      obtain ⟨q,_,g⟩ := pr.closed closed
      exact rest.earlier _ _ _ p q (g _ miss) _ mem
    refine ⟨⟨?_,first.bound,rest.check.2⟩,?_,⟨?_,rest.absent⟩,first.move.trans rest.move,?_,earlier⟩
    · rw [List.map_cons,checkFrom,Bool.and_eq_true]
      exact ⟨first.accept,rest.check.1⟩
    · rw [List.map_cons,recommendationsFrom,Bool.and_eq_true]
      exact ⟨first.suggest,rest.recommended⟩
    · intro i k closed miss
      obtain ⟨u,live⟩ := reports_live miss.1
      have kind := (zone.atObject (ledger.closed closed) live).1
      exact earlier _ _ _ live ((ledger.live live).closed closed) ((absent_iff kind live _).mp miss)
    intro event mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact first.move.transition
    exact rest.forward _ mem

theorem ecma_histories (zone : Zone opts P h) {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scoped P (engine r opts host sort) step) :
    Conforms opts P (engine r opts host sort) initial h trace f ∧
      ∀ t u, P t → f.objects t = some u →
        MethodTable r opts (engine r opts host sort) f t u (fun _ => False) := by
  have ok := histories run safe zone (seen := initial) (fun _ => .inl rfl)
  exact ⟨ok,fun _ _ mem live => table live (ok.move.next.atObject mem live).1⟩

/-- When the observation history is restricted to property methods,
there is no hypothesis on executing the function's code. -/
theorem properties (zone : Zone opts P h) {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ScopedTrace P trace)
    (ops : ∀ step ∈ trace, match step.event with | .answer _ method _ => Common method) :
    Conforms opts P (engine r opts host sort) initial h trace f := by
  refine (ecma_histories zone run ?_).1
  intro step mem
  have shared := ops step mem
  have inputs := safe _ mem
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer =>
    obtain ⟨inside,valid,localOK⟩ := inputs
    exact ⟨inside,valid,localOK,fun no => (no shared).elim⟩

end Ecma262.Runtime.InvariantAudit.Callable
