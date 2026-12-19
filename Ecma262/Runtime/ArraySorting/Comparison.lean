module

public import Ecma262.Runtime.ArraySplice.Schedule
public import Ecma262.Runtime.StableSort

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords OperatorsAudit
open Ecma262.Runtime.Sort (Observation Prepared Mode)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {recv cmp x y : Value} {mode : Mode}
  {h m z : Heap} {st : Prepared} {obs : Observation}

/-- Compare translated UTF-16 units in lexicographic order, preserving
the two actual ToString observations on the schedule. -/
def compareText (a b : JSString) : Observation :=
  ⟨if a.val < b.val then Number.one.unaryMinus
   else if b.val < a.val then .one else .zero,some (a,b)⟩

/-- Undefined bypasses all user code, including a supplied comparator.
A custom comparator is called with undefined as its receiver, then its
result is converted to a Number. Only NaN is replaced by positive zero. -/
def comparison (δ : Dispatch) (r : Realm) (cmp x y : Value) : Effect Observation :=
  if x = .undefined ∧ y = .undefined then success ⟨.zero,none⟩
  else if x = .undefined then success ⟨.one,none⟩
  else if y = .undefined then success ⟨Number.one.unaryMinus,none⟩
  else if cmp ≠ .undefined then
    followed (dispatchCall δ cmp .undefined [x,y]) fun answer =>
    followed (coercion δ (toNumber r.options answer)) fun number =>
      success ⟨if number.isNaN then .zero else number,none⟩
  else
    followed (coercion δ (toJSString r.options x)) fun a =>
    followed (coercion δ (toJSString r.options y)) fun b =>
      success (compareText a b)

private theorem less (a b : JSString) :
    coercion δ (isLessThan r.options (.string a) (.string b) true) =
      success (some (decide (a.val < b.val))) := rfl

theorem compare_eq :
    run δ (Sort.compareObserved r cmp x y) = comparison δ r cmp x y := by
  simp only [Sort.compareObserved,comparison,Bind.bind,pure,run_if,run_bind,run_call,
    run_coercion,run_done,less,followed_success]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  congr 1
  funext a
  congr 1
  funext b
  by_cases ab : a.val < b.val <;> by_cases ba : b.val < a.val <;> simp [compareText,ab,ba]

theorem elements_eq :
    run δ (Sort.compareArrayElements r x y cmp) =
      followed (comparison δ r cmp x y) (fun answer => success answer.number) := by
  simp only [Sort.compareArrayElements,Bind.bind,pure,run_bind,compare_eq,run_done]

theorem never_nan (pass : comparison δ r cmp x y h z (.ok obs)) : obs.number ≠ .nan := by
  unfold comparison at pass
  split at pass
  · cases pass.2; intro eq; cases eq
  split at pass
  · cases pass.2; intro eq; cases eq
  split at pass
  · cases pass.2; intro eq; cases eq
  split at pass
  · obtain ⟨_,_,_,more⟩ := followed_ok.mp pass
    obtain ⟨_,n,_,_,eq⟩ := followed_ok.mp more
    cases eq
    cases n <;> intro eq <;> cases eq
  · obtain ⟨_,a,_,more⟩ := followed_ok.mp pass
    obtain ⟨_,b,_,_,eq⟩ := followed_ok.mp more
    cases eq
    simp only [compareText]
    split <;> try split
    all_goals intro eq; cases eq

def allocateResult (r : Realm) (mode : Mode) (o : ObjectId) (n : Nat) : Effect ObjectId :=
  if mode = .copy then ArrayPublic.Species.ordinary r n else success o

def ready (δ : Dispatch) (r : Realm) (mode : Mode) (recv : Value) : Effect Prepared :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
  followed (allocateResult r mode o n) fun a => success ⟨o,n,a⟩

/-- The comparator check precedes ToObject, the length snapshot and
the allocation of toSorted's result. -/
def setup (δ : Dispatch) (r : Realm) (mode : Mode) (recv cmp : Value) : Effect Prepared :=
  if cmp ≠ .undefined then
    followed (slot Cell.callable cmp) fun yes =>
      if yes then ready δ r mode recv else failure .typeError
  else ready δ r mode recv

theorem prepare_eq : run δ (Sort.prepare r mode recv cmp) = setup δ r mode recv cmp := by
  have length : ∀ o, run δ (lengthOfArrayLike r o) =
      RegExpReplaceAudit.readLength δ r o lengthKey := fun _ => RegExpReplaceAudit.run_length
  simp only [Sort.prepare,setup,ready,allocateResult,ArrayPublic.receiver,Bind.bind,pure,
    run_if,run_bind,run_callable,run_object,length,run_done,ArrayPublic.Species.run_ordinary,
    beq_iff_eq,run_raise,followed_assoc,followed_success]
  cases mode <;> simp only [reduceCtorEq,ite_true,ite_false,followed_success]

theorem prepared (ok : setup δ r mode recv cmp h z (.ok st)) :
    st.length < 2^53 ∧ (mode = .inPlace → st.destination = st.obj) ∧
      (mode = .copy → st.length < 2^32 ∧
        z.objects st.destination = some (ArrayInstances.initial r st.length)) := by
  have main : ∀ m, ready δ r mode recv m z (.ok st) →
      st.length < 2^53 ∧ (mode = .inPlace → st.destination = st.obj) ∧
      (mode = .copy → st.length < 2^32 ∧
        z.objects st.destination = some (ArrayInstances.initial r st.length)) := by
    intro m pass
    obtain ⟨_,⟨o,n⟩,info,rest⟩ := followed_ok.mp pass
    obtain ⟨_,a,created,rfl,eq⟩ := followed_ok.mp rest
    cases eq
    refine ⟨ArrayPublic.bound info,?_,?_⟩
    · intro inplace
      subst mode
      exact Except.ok.inj created.2
    · intro copy
      subst mode
      simp only [allocateResult,ite_true,ArrayPublic.Species.ordinary] at created
      split at created
      · cases created.2
      obtain ⟨_,_,rfl,eq⟩ := created
      cases eq
      exact ⟨by dsimp only; omega,Heap.get_set ..⟩
  unfold setup at ok
  split at ok
  · obtain ⟨m,(_|_),_,rest⟩ := followed_ok.mp ok
    · cases rest.2
    · exact main m rest
  · exact main _ ok

end Ecma262.Runtime.ArraySorting
