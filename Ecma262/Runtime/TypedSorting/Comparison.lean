module

public import Ecma262.Runtime.TypedSorting.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords OperatorsAudit
open Ecma262.Runtime.Sort
open SortDispatch (Prefix)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

variable {δ : Dispatch} {policy : Policy} {r : Realm} {cmp x y : Value} {o : ObjectId}
  {items values : List Value} {h start z : Heap}
  {history : List (Event items.length)} {out : Outcome (List Value)}
  {π : Permutation items.length}

/-- A comparator function executes before ToNumber and may throw or
mutate the array. Without it, mismatched operands have no result because
the draft requires a common numeric type. -/
def elements (δ : Dispatch) (r : Realm) (cmp x y : Value) : Effect Number :=
  if cmp ≠ .undefined then
    followed (dispatchCall δ cmp .undefined [x,y]) fun result =>
    followed (coercion δ (toNumber r.options result)) fun n =>
      success (if n.isNaN then .zero else n)
  else match x,y with
  | .number _,.number _ | .bigint _,.bigint _ => success (table x y)
  | _,_ => unavailable

def compare (δ : Dispatch) (r : Realm) (cmp x y : Value) : Effect Observation :=
  followed (elements δ r cmp x y) fun n => success ⟨n,none⟩

theorem elements_eq :
    run δ (TypedFn.compareTypedArrayElements r x y cmp) = elements δ r cmp x y := by
  unfold elements TypedFn.compareTypedArrayElements
  split
  · simp only [Bind.bind,pure,run_bind,run_call,run_coercion,run_done]
  cases x <;> cases y <;> try exact run_missing
  · simp only [numeric,table,pure,run_done]
  · simp only [table,sign,run_if,pure,run_done]
    split <;> try split
    all_goals rfl

theorem compare_eq :
    run δ (TypedFn.compareObserved r cmp x y) = compare δ r cmp x y := by
  simp only [compare,TypedFn.compareObserved,Bind.bind,pure,run_bind,elements_eq,run_done]

theorem compare_user (custom : cmp ≠ .undefined) :
    compare δ r cmp x y =
      followed (dispatchCall δ cmp .undefined [x,y]) fun result =>
      followed (coercion δ (toNumber r.options result)) fun n =>
        success ⟨if n.isNaN then .zero else n,none⟩ := by
  unfold compare elements
  rw [ite_eq_left custom]
  simp only [followed_assoc,followed_success]

/-- A comparison history is extended only for successful comparisons.
A failing call cannot be followed by another call or permutation. -/
def compared (δ : Dispatch) (policy : Policy) (r : Realm) (o : ObjectId)
    (cmp : Value) (items : List Value) : Effect (List Value) := fun start z answer =>
  match answer with
  | .ok values =>
    ∃ history π, Prefix δ policy o (TypedFn.compareObserved r cmp) items start z history ∧
      policy.next o items z history = .finish π ∧
      Allowed δ o (TypedFn.compareObserved r cmp) items start false history π ∧
      values = permute items π
  | .error e =>
    ∃ h history i j, Prefix δ policy o (TypedFn.compareObserved r cmp) items start h history ∧
      policy.next o items h history = .compare i j ∧
      compare δ r cmp (items.get i) (items.get j) h z (.error e)

private theorem forward
    (run : Schedule δ policy o (TypedFn.compareObserved r cmp) items start false h history z out)
    (prior : Prefix δ policy o (TypedFn.compareObserved r cmp) items start h history) :
    compared δ policy r o cmp items start z out := by
  induction run with
  | finish decision allowed => exact ⟨_,_,prior,decision,allowed,rfl⟩
  | abrupt decision effect =>
    exact ⟨_,_,_,_,prior,decision,by rw [← compare_eq]; exact effect⟩
  | next decision effect rest ih => exact ih (.next prior decision effect)

private theorem rewind {c : Comparison} (prior : Prefix δ policy o c items start h history)
    (last : Schedule δ policy o c items start false h history z out) :
    Schedule δ policy o c items start false start [] z out := by
  induction prior with
  | initial => exact last
  | next prior decision effect ih => exact ih (.next decision effect last)

theorem compared_iff :
    Schedule δ policy o (TypedFn.compareObserved r cmp) items start false start [] z out ↔
    compared δ policy r o cmp items start z out := by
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

/-- For typed arrays the variable-ToString exception never applies.
Every compatible table induces the required stable order. -/
theorem order (ok : compared δ policy r o cmp items start z (.ok values)) :
    ∃ π, values = permute items π ∧
      ∀ f, Compatible δ o (TypedFn.compareObserved r cmp) items start f → Stable items f π := by
  obtain ⟨_,_,_,_,allowed,eq⟩ := ok
  exact ⟨_,eq,fun _ possible => ArraySorting.stable allowed possible (fun d => nomatch d)⟩

/-- No heap changes can occur in default comparisons, and their
numeric ordering is mandatory even under a nonstandard legal policy. -/
theorem default_order (uniform : Uniform items)
    (ok : compared δ policy r o .undefined items start z out) :
    z = start ∧ ∃ π, out = .ok (permute items π) ∧ Stable items table π := by
  have unchanged : ∀ h history, Prefix δ policy o (TypedFn.compareObserved r .undefined)
      items start h history → h = start := by
    intro h history trace
    induction trace with
    | initial => rfl
    | @next i j h history h' obs prior decision effect ih =>
      rw [default_program r (uniform _ (items.get_mem _) _ (items.get_mem _))] at effect
      cases effect
      exact ih
  cases out with
  | ok values =>
    obtain ⟨π,eq,stable⟩ := order ok
    obtain ⟨_,_,trace,_,_,_⟩ := ok
    exact ⟨unchanged _ _ trace,π,congrArg Except.ok eq,stable _ (consistent uniform).toCompatible⟩
  | error e =>
    obtain ⟨_,_,_,_,_,_,failed⟩ := ok
    rw [← compare_eq,default_program r (uniform _ (items.get_mem _) _ (items.get_mem _))] at failed
    cases failed

theorem concrete_complete (valid : Uniform items) :
    ∃ π, compared δ StableSort.policy r o .undefined items start start (.ok (permute items π)) ∧
      Stable items table π := by
  obtain ⟨z,out,run⟩ := StableSort.terminates (δ := δ) (obj := o) (start := start)
    (items := items) (cmp := TypedFn.compareObserved r .undefined) (defaultArray := false)
    .initial (fun _ _ _ i j _ => by
      rw [default_program r (valid _ (items.get_mem i) _ (items.get_mem j))]
      exact ⟨_,_,.done⟩)
  have checked := compared_iff.mp run
  obtain ⟨rfl,π,rfl,stable⟩ := default_order valid checked
  exact ⟨π,checked,stable⟩

end Ecma262.Runtime.TypedSorting
