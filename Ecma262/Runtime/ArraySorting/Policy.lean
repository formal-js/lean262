module

public import Ecma262.Runtime.ArraySorting.Read

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords
open Ecma262.Runtime.Sort
open SortDispatch (Prefix)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {policy : Policy} {o : ObjectId} {cmp : Value} {r : Realm}
  {items values : List Value} {history : List (Event items.length)} {h start z : Heap}
  {π : Permutation items.length} {out : Outcome (List Value)} {f g : Table}
  {c : Comparison} {defaultArray : Bool}

/-- The policy sees only the already completed comparisons. A failure
is terminal. A permutation is checked even if a later write will fail. -/
def compared (δ : Dispatch) (policy : Policy) (r : Realm) (o : ObjectId) (cmp : Value)
    (items : List Value) : Effect (List Value) := fun start z out =>
  match out with
  | .ok values =>
    ∃ history π, Prefix δ policy o (compareObserved r cmp) items start z history ∧
      policy.next o items z history = .finish π ∧
      Allowed δ o (compareObserved r cmp) items start (cmp == .undefined) history π ∧
      values = permute items π
  | .error e =>
    ∃ h history i j, Prefix δ policy o (compareObserved r cmp) items start h history ∧
      policy.next o items h history = .compare i j ∧
      comparison δ r cmp (items.get i) (items.get j) h z (.error e)

private theorem forward
    (run : Schedule δ policy o (compareObserved r cmp) items start
      (cmp == .undefined) h history z out)
    (prior : Prefix δ policy o (compareObserved r cmp) items start h history) :
    compared δ policy r o cmp items start z out := by
  induction run with
  | finish decision allowed => exact ⟨_,_,prior,decision,allowed,rfl⟩
  | abrupt decision effect =>
    exact ⟨_,_,_,_,prior,decision,by rw [← compare_eq]; exact effect⟩
  | next decision effect rest ih => exact ih (.next prior decision effect)

private theorem rewind (prior : Prefix δ policy o c items start h history)
    (last : Schedule δ policy o c items start defaultArray h history z out) :
    Schedule δ policy o c items start defaultArray start [] z out := by
  induction prior with
  | initial => exact last
  | next prior decision effect ih => exact ih (.next decision effect last)

theorem compared_iff :
    Schedule δ policy o (compareObserved r cmp) items start
      (cmp == .undefined) start [] z out ↔ compared δ policy r o cmp items start z out := by
  refine ⟨fun p => forward p .initial,?_⟩
  cases out with
  | ok values =>
    rintro ⟨history,π,prior,decision,allowed,rfl⟩
    exact rewind prior (.finish decision allowed)
  | error e =>
    rintro ⟨h,history,i,j,prior,decision,failed⟩
    rw [← compare_eq] at failed
    exact rewind prior (.abrupt decision failed)

theorem compared_length (ok : compared δ policy r o cmp items start z (.ok values)) :
    values.length = items.length := by
  obtain ⟨_,π,_,_,_,rfl⟩ := ok
  exact permute_length ..

/-- A total comparator table fixes the answer even for any other
compatible table. This uses actual comparisons at the initial heap. -/
theorem agreement (total : Consistent δ o c items start f)
    (other : Compatible δ o c items start g) (i j : Fin items.length) :
    f (items.get i) (items.get j) = g (items.get i) (items.get j) := by
  obtain ⟨m,obs,done⟩ := total.total _ .initial _ (items.get_mem i) _ (items.get_mem j)
  obtain ⟨_,eq,first⟩ := total.returns _ .initial _ (items.get_mem i)
    _ (items.get_mem j) _ _ done
  obtain ⟨_,eq',second⟩ := other.returns _ .initial _ (items.get_mem i)
    _ (items.get_mem j) _ _ done
  cases eq; cases eq'
  exact first.symm.trans second

theorem stable (allowed : Allowed δ o c items start defaultArray history π)
    (table : Compatible δ o c items start f)
    (fixed : defaultArray = true → ¬variableStrings items history) :
    Stable items f π := by
  cases allowed with
  | stable total law =>
    constructor
    · intro i j neg
      rw [← agreement total table i j] at neg
      exact law.before i j neg
    · intro i j lt eq
      rw [← agreement total table i j] at eq
      exact law.tied i j lt eq
  | inconsistent bad => exact False.elim (bad ⟨f,table⟩)
  | changing d varied => exact False.elim (fixed d varied)
  | partialTable _ _ all => exact all f table

/-- For every admissible policy, stability holds except where a
comparison table is impossible or the default strings actually varied.
Original occurrence indices distinguish duplicate values. -/
theorem order (ok : compared δ policy r o cmp items start z (.ok values)) :
    ∃ history π, Prefix δ policy o (compareObserved r cmp) items start z history ∧
      values = permute items π ∧
      (∀ f, Compatible δ o (compareObserved r cmp) items start f →
        (cmp = .undefined → ¬variableStrings items history) → Stable items f π) := by
  obtain ⟨history,π,trace,_,legal,eq⟩ := ok
  exact ⟨_,_,trace,eq,fun _ tbl fixed => stable legal tbl (fun d => fixed (beq_iff_eq.mp d))⟩

/-- The supplied concrete stable policy proves the stronger result
for every compatible table. The bound counts completed calls and
requires neither consistency nor absence of side effects. -/
theorem concrete (ok : compared δ StableSort.policy r o cmp items start z (.ok values)) :
    ∃ history π, Prefix δ StableSort.policy o (compareObserved r cmp) items start z history ∧
      2 * history.length ≤ items.length * (items.length-1) ∧ values = permute items π ∧
      ∀ f, Compatible δ o (compareObserved r cmp) items start f → Stable items f π := by
  obtain ⟨history,π,trace,stop,_,eq⟩ := ok
  exact ⟨_,_,trace,StableSort.prefix_bound trace,eq,StableSort.universally_stable trace stop⟩

/-- Even an abruptly terminating comparison contributes to the bound.
There are no comparisons after that failing call. -/
theorem concrete_error (bad : compared δ StableSort.policy r o cmp items start z (.error e)) :
    ∃ h history i j, Prefix δ StableSort.policy o (compareObserved r cmp) items start h history ∧
      2 * (history.length+1) ≤ items.length * (items.length-1) ∧
      StableSort.policy.next o items h history = .compare i j ∧
      comparison δ r cmp (items.get i) (items.get j) h z (.error e) := by
  obtain ⟨h,history,i,j,trace,request,failed⟩ := bad
  refine ⟨_,_,_,_,trace,?_,request,failed⟩
  rw [← StableSort.twice_comparisons]
  exact Nat.mul_le_mul_left 2 (StableSort.ask_bound request)

end Ecma262.Runtime.ArraySorting
