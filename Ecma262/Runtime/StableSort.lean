module

public import Ecma262.Runtime.StableSort.Correct
public import Ecma262.Runtime.SortDispatch

@[expose] public section

namespace Ecma262.Runtime.StableSort
open Ecma262.Runtime.Sort Ecma262.Runtime.SortDispatch

def decision : Plan n (Permutation n) → Decision n
  | .done π => .finish π
  | .ask i j _ => .compare i j

def choose (history : List (Event n)) : Decision n :=
  decision ((algorithm n).replay history)

/-- A concrete sequence of ECMAScript comparisons, reconstructed from
the runtime's answer history. Only the interpreter performs comparisons. -/
def policy : Policy where
  next _ _ _ history := choose history

def install (δ : Dispatch) : Dispatch := {δ with sortPolicy := some policy}

theorem eval_feed {p : Plan n (Permutation n)} {i j : Fin n} {v : Number}
    {comp : Matrix n} (request : decision p = .compare i j) (answer : v = comp i j) :
    (p.feed v).eval comp = p.eval comp := by
  cases p with
  | done => contradiction
  | ask x y next => cases request; rw [answer]; rfl

theorem finished {p : Plan n (Permutation n)} {π : Permutation n}
    (stop : decision p = .finish π) : p = .done π := by
  cases p with
  | done => cases stop; rfl
  | ask => contradiction

theorem ask_bound {history : List (Event n)} {i j : Fin n}
    (request : choose history = .compare i j) : history.length < comparisons n := by
  have bound := (algorithm_bounded n).replay history
  unfold choose at request
  cases eqn : (algorithm n).replay history with
  | done => rw [eqn] at request; contradiction
  | ask x y next =>
    rw [eqn] at bound
    by_cases lt : history.length < comparisons n
    · exact lt
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lt)] at bound; contradiction

variable {δ : Dispatch} {obj : ObjectId} {cmp : Comparison} {items : List Value}
  {start h h' : Heap} {history : List (Event items.length)} {π : Permutation items.length}
  {f : Table} {defaultArray : Bool}

theorem reachable {p : Policy} (trace : Prefix δ p obj cmp items start h history) :
    Reachable δ cmp items start h := by
  induction trace with
  | initial => exact .initial
  | next prior request run ih => exact .next ih (items.get_mem _) (items.get_mem _) run

theorem prefix_bound (trace : Prefix δ policy obj cmp items start h history) :
    2 * history.length ≤ items.length * (items.length - 1) := by
  rw [← twice_comparisons]
  apply Nat.mul_le_mul_left
  cases trace with
  | initial => exact Nat.zero_le _
  | next prior request run => exact ask_bound request

/-- A single executed history refines the pure ordering calculation for
*each* compatible completion, even if some unchosen pairs cannot be run. -/
theorem residual_eq (compatible : Compatible δ obj cmp items start f)
    (trace : Prefix δ policy obj cmp items start h history) :
    ((algorithm items.length).replay history).eval (table items f) =
      (algorithm items.length).eval (table items f) := by
  induction trace with
  | initial => rfl
  | next prior request run ih =>
    obtain ⟨obs,equal,answer⟩ := compatible.returns _ (reachable prior)
      _ (items.get_mem _) _ (items.get_mem _) _ _ run
    cases equal
    rw [Plan.replay]
    exact (eval_feed request answer).trans ih

theorem universally_stable (trace : Prefix δ policy obj cmp items start h history)
    (stop : policy.next obj items h history = .finish π)
    (f : Table) (compatible : Compatible δ obj cmp items start f) : Stable items f π := by
  have agrees := residual_eq compatible trace
  rw [finished stop] at agrees
  change π = _ at agrees
  rw [agrees]
  exact algorithm_stable compatible.laws

theorem legal : LegalAt δ policy obj cmp items start defaultArray := by
  intro h history π trace stop
  by_cases has : ∃ f, Compatible δ obj cmp items start f
  · by_cases total : ∃ f, Consistent δ obj cmp items start f
    · obtain ⟨f,ok⟩ := total
      exact .stable ok (universally_stable trace stop _ ok.toCompatible)
    · exact .partialTable has total (universally_stable trace stop)
  · exact .inconsistent has

theorem admissible (configured : δ.sortPolicy = some policy) :
    Admissible δ policy :=
  ⟨configured,fun _ _ _ _ _ _ _ _ => legal⟩

theorem installed (δ : Dispatch) : Admissible (install δ) policy := admissible rfl

/-- If each pair can complete normally at every reachable heap, the
partial-table case vanishes and the original alternatives are exhaustive. -/
theorem total_cases (total : ∀ h, Reachable δ cmp items start h →
    ∀ x ∈ items, ∀ y ∈ items, ∃ h' result, Runs δ h (cmp x y) h' (.ok result)) :
    Allowed δ obj cmp items start defaultArray history π ↔
      (∃ f, Consistent δ obj cmp items start f ∧ Stable items f π) ∨
      (¬∃ f, Compatible δ obj cmp items start f) ∨
      defaultArray = true ∧ variableStrings items history := by
  constructor
  · intro order
    cases order with
    | stable ok sorted => exact .inl ⟨_,ok,sorted⟩
    | inconsistent bad => exact .inr (.inl bad)
    | changing deflt varies => exact .inr (.inr ⟨deflt,varies⟩)
    | partialTable someTable partialOnly _ =>
      obtain ⟨f,possible⟩ := someTable
      exact False.elim (partialOnly ⟨f,possible,total⟩)
  · rintro (⟨f,ok,sorted⟩|bad|⟨deflt,varies⟩)
    · exact .stable ok sorted
    · exact .inconsistent bad
    · exact .changing deflt varies

/-- Whenever the requested comparisons have outcomes, a finite schedule
exists. An abrupt comparison immediately gives the terminal outcome. No
consistency, determinism or preservation premise is needed for termination. -/
theorem terminates {h : Heap} {history : List (Event items.length)}
    (trace : Prefix δ policy obj cmp items start h history)
    (canRun : ∀ h history, Prefix δ policy obj cmp items start h history →
      ∀ i j, policy.next obj items h history = .compare i j →
      ∃ h' result, Runs δ h (cmp (items.get i) (items.get j)) h' result) :
    ∃ last result, Schedule δ policy obj cmp items start defaultArray h history last result := by
  cases request : policy.next obj items h history with
  | finish π => exact ⟨_,_,.finish request (legal h history π trace request)⟩
  | compare i j =>
    obtain ⟨after,out,run⟩ := canRun h history trace i j request
    cases out with
    | error err => exact ⟨_,_,.abrupt request run⟩
    | ok obs =>
      obtain ⟨last,result,rest⟩ := terminates
        (.next trace request run) canRun
      exact ⟨last,result,.next request run rest⟩
termination_by comparisons items.length - history.length
decreasing_by
  have := ask_bound request
  rw [List.length_cons]
  omega

theorem scheduled_order {result : Outcome (List Value)}
    (steps : Schedule δ policy obj cmp items start defaultArray h history h' result)
    (prior : Prefix δ policy obj cmp items start h history) :
    ∀ out, result = .ok out → ∃ π, out = permute items π ∧
      ∀ f, Compatible δ obj cmp items start f → Stable items f π := by
  induction steps with
  | finish stop _ =>
    intro out eq
    cases eq
    exact ⟨_,rfl,universally_stable prior stop⟩
  | abrupt => intro out eq; cases eq
  | next request run rest ih => exact ih (.next prior request run)

/-- The actual interpreter loop on successful completion returns the
same stable permutation for all compatible comparator tables. -/
theorem ordered {out : List Value} (configured : δ.sortPolicy = some policy)
    (steps : Repeats δ h [] (advance obj cmp items) h' (.ok out)) :
    ∃ π, out = permute items π ∧
      ∀ f, Compatible δ obj cmp items h f → Stable items f π :=
  scheduled_order (toSchedule configured (legal (defaultArray := false)) .initial steps)
    .initial _ rfl

end Ecma262.Runtime.StableSort
