module

public import Ecma262.Runtime.WeakContinuity.History

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity
open WeakConstructors WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {env : JobSchedule.Environment} {t : JobSchedule.Trace} {Q : Type u}
    {hooks : HostHooks env t Q} {a n i j : Nat} {p : Continuation Q} {b : Batch t i j p}
    {r initial : Realm} {fn o : ObjectId} {v : Value} {args : List Value} {h : Heap}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- The interior positions used for publishing tickets inside a
simultaneous collection are not observable evaluation cuts. -/
def Cut (hooks : HostHooks env t Q) (n : Nat) : Prop :=
  ∀ i j p b, hooks.batch i j p b → n ≤ i ∨ j ≤ n

def Starts (hooks : HostHooks env t Q) (n : Nat) : Prop :=
  ∃ j p b, hooks.batch n j p b

/-- Execution evidence supplementing the scheduling interface.
Each ordinary tick must have a checked program at the host's actual
dispatch, including its full result heap. Idle ticks use Work.done.
Registered collections and host resets have their own execution rules. -/
structure Execution (hooks : HostHooks env t Q) : Prop where
  work : ∀ n a, Cut hooks n → ¬Starts hooks n → ¬hooks.clear n a →
    ∃ (α : Type) (p : Program α) (out : Outcome α),
      Work (env.dispatch a) (t.heap n a) p (t.heap (n+1) a) out

theorem after_batch (registered : hooks.batch i j p b) : Cut hooks j := by
  intro first after _ _ other
  rcases hooks.disjoint _ _ _ _ _ _ _ _ registered other with before | later | ⟨_,eq,_⟩
  · exact .inl before
  · exact .inr (Nat.le_trans later (Nat.le_of_lt b.interval))
  · exact .inr (Nat.le_of_eq eq.symm)

theorem after_work (atCut : Cut hooks n) (ordinary : ¬Starts hooks n) :
    Cut hooks (n+1) := by
  intro i j p b registered
  rcases atCut i j p b registered with before|after
  · by_cases same : n = i
    · subst i; exact False.elim (ordinary ⟨_,_,_,registered⟩)
    exact .inl (by omega)
  exact .inr (by omega)

theorem Execution.steps (e : Execution hooks) (a : Nat) {n i : Nat} (le : n ≤ i)
    (start : Cut hooks n) (stop : Cut hooks i) : Steps hooks a n i := by
  by_cases eq : n = i
  · subst i; exact .refl
  by_cases starts : Starts hooks n
  · obtain ⟨j,p,b,registered⟩ := starts
    have before := b.interval
    have bound : j ≤ i := (stop n j p b registered).resolve_left (by omega)
    exact (Steps.collect .refl registered).trans
      (e.steps a bound (after_batch registered) stop)
  · have next : Steps hooks a n (n+1) := by
      by_cases clear : hooks.clear n a
      · exact .clear .refl clear
      obtain ⟨_,_,_,work⟩ := e.work n a start starts clear
      exact .work .refl work
    exact next.trans (e.steps a (by omega : n+1 ≤ i) (after_work start starts) stop)
termination_by i-n
decreasing_by all_goals omega

/-- A saved public method invoked at a later cut in the same synchronous
sequence must read exactly the first referent and append it once. -/
theorem Execution.consistent (e : Execution hooks)
    (dispatch : env.dispatch a = ecmaDispatch initial opts host policy)
    (entry : Method r h fn)
    (first : Runs (env.dispatch a) h (call (.object fn) (.object o) args)
      (t.heap n a) (.ok v))
    (defined : v ≠ .undefined)
    (le : n ≤ i) (start : Cut hooks n) (stop : Cut hooks i)
    (sync : ∀ z, n ≤ z → z < i → hooks.synchronous z a)
    (again : List Value) (f : Heap) (out : Outcome Value) :
    Runs (env.dispatch a) (t.heap i a) (call (.object fn) (.object o) again) f out ↔
      f = keep (t.heap i a) v ∧ out = .ok v := by
  rw [dispatch] at first ⊢
  exact read_again entry first defined (e.steps a le start stop) sync again f out

end Ecma262.Runtime.WeakContinuity
