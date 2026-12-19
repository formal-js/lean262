import Ecma262.Runtime.DestructuringAudit

namespace Checks.DestructuringAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ReferenceRecords
open Ecma262.Runtime.DestructuringAudit Ecma262.Runtime.ArgumentAudit

variable {r : Realm} {δ : Dispatch} {strict : Bool} {env : Option EnvId}
    {h mid final : Heap} {it : IteratorRecord}

/-- Duplicates remain in the exclusion list. Symbols use the same
membership rule as String keys. Even [[GetOwnProperty]] is suppressed. -/
theorem excluded (obj dst : ObjectId) (key : Key) (seen more : List Key)
    (skip : key ∈ seen) :
    copyKeys δ dst obj seen (key :: key :: more) = copyKeys δ dst obj seen more := by
  simp only [copyKeys,copyOne,skip,ite_true,followed_success]

theorem failed_key_before_target (source : Value) (coercible : source ≠ .undefined ∧ source ≠ .null)
    (e : PatternElement) (rest : Option PatternTarget) (more : List PatternProperty) :
    run δ (Destructuring.objectPattern r strict
      (⟨⟨true,.raise .rangeError⟩,e⟩ :: more) rest source env) =
        ReferenceRecords.failure .rangeError := by
  rw [run_object_pattern,object,ite_eq_right (not_or.mpr coercible),properties,
    run_raise,followed_failure,followed_failure]

/-- The target expression can change the state in which [[Get]] is
called. The default then receives the binding name, but assigning to a
non-identifier suppresses NamedEvaluation. -/
theorem computed_assignment (o : ObjectId) (key : Key) (x : Syntax.Expr)
    (notIdentifier : x.isIdentifierRef = false) (fallback : Evaluation)
    (named : JSString → Program Value) :
    let e : PatternElement := ⟨.expression (x.eval r) x.assignedName,some (.anonymous fallback named)⟩
    run δ (Destructuring.keyed r strict none e (.object o) key) =
      followed (run δ (x.eval r)) fun lhs =>
      followed (method δ o (.get key (.object o))) fun value =>
      followed (if value = .undefined then evaluateValue δ r fallback else success value)
        fun finalValue => put δ r lhs finalValue := by
  simp only [run_keyed,keyed,target,objectFor,followed_assoc,followed_success]
  congr 1
  funext lhs
  congr 1
  funext value
  simp only [receive,initial,PatternTarget.assignedName,IR.Expr.assignedName,
    notIdentifier,Bool.false_eq_true,ite_false,DestructuringAudit.assign]

theorem binding_name (n : JSString) (key : Key) (o : ObjectId) (fallback : Evaluation)
    (named : JSString → Program Value) (id : EnvId) :
    let e : PatternElement := ⟨.bindingName n,some (.anonymous fallback named)⟩
    run δ (Destructuring.keyed r strict (some id) e (.object o) key) =
      followed (lookup δ strict (some id) n) fun ref =>
      followed (method δ o (.get key (.object o))) fun value =>
      followed (if value = .undefined then run δ (named n) else success value)
        fun finalValue => initBinding δ ref finalValue := by
  simp only [run_keyed,keyed,target,objectFor,followed_assoc,followed_success]
  congr 1

/-- A failed next/done/value read suppresses any lookup of return, even
when a rest target remains after the element. -/
theorem abrupt_step (source : Value)
    (acquired : sync δ r source h mid (.ok it))
    (step : ArgumentAudit.stepValue δ r it mid final (.error err))
    (p : AssignmentPatternCode) (init : Option AssignmentRhs) (more : List PatternEntry)
    (holes : Nat) (rest : Option PatternTarget) :
    Runs δ h (Destructuring.arrayPattern r strict
      (⟨0,⟨.assignment p,init⟩⟩ :: more) holes rest source none) final (.error err) := by
  apply (array_iff ..).mpr
  refine .inr ⟨mid,it,final,(it.finish,.error err),acquired,?_,?_⟩
  · simp only [entries,thenIterator,DestructuringAudit.skip,followed_success,element,target,
      inspect_success,readValue,sync_open _ acquired,Bool.false_eq_true,ite_false]
    apply followed_ok.mpr
    refine ⟨final,(it.finish,.error err),?_,rfl,rfl⟩
    exact followed_ok.mpr ⟨final,(it.finish,.error err),⟨final,_,step,rfl,rfl⟩,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem target_abrupt (source : Value)
    (acquired : sync δ r source h mid (.ok it))
    (x : Syntax.Expr) (failed : Runs δ mid (x.eval r) interim (.error err))
    (closed : cleanup δ it interim final outcome)
    (more : List PatternEntry) (trailing : Nat) (rest : Option PatternTarget) :
    Runs δ h (Destructuring.arrayPattern r strict
      (⟨0,⟨.expression (x.eval r) x.assignedName,none⟩⟩ :: more) trailing rest source none) final
        (IteratorRecord.closeDecision (.error err) outcome) := by
  apply (array_iff ..).mpr
  refine .inr ⟨mid,it,interim,(it,.error err),acquired,?_,?_⟩
  · simp only [entries,thenIterator,DestructuringAudit.skip,followed_success,element,target]
    apply followed_ok.mpr
    refine ⟨interim,(it,.error err),?_,rfl,rfl⟩
    exact ⟨interim,.error err,.inr ⟨_,failed,rfl⟩,rfl,rfl⟩
  · simp only [finish,sync_open _ acquired,Bool.false_eq_true,ite_false]
    exact ⟨_,closed,rfl⟩

/-- Failing elision is not a value read and cannot re-enter cleanup. -/
theorem hole_step_failure (openIt : it.done = false)
    (step : stepObject δ r it h final (.error err)) (n : Nat) :
    Runs δ h (Destructuring.elision r it (n+1)) final (.ok (it.finish,.error err)) ∧
    (Runs δ final (Destructuring.finishIterator r (it.finish,.error err)) mid out ↔
      mid = final ∧ out = .error err) := by
  suffices answer : Runs δ h (Destructuring.elision r it (n+1)) final
      (.ok (it.finish,.error err)) from ⟨answer,elision_no_close _ answer⟩
  change run δ _ _ _ _
  rw [run_elision,DestructuringAudit.skip,ite_eq_right (by simp [openIt])]
  exact ⟨_,_,step,rfl,rfl⟩

/-- An initializer can still throw after exhaustion. The user's return method
is no longer consulted, even though property assignment has not begun. -/
theorem exhausted_initializer (p : AssignmentPatternCode)
    (fallback : Evaluation) (failed : Runs δ h (evalValue r fallback) final (.error err)) :
    Runs δ h (do
        let response ← Destructuring.iteratorElement r strict none it.finish
          ⟨.assignment p,some (.expression fallback)⟩
        Destructuring.finishIterator r response)
      final (.error err) := by
  change run δ _ _ _ _
  simp only [Bind.bind,run_bind,run_element,element,target,inspect_success,
    readValue,IteratorRecord.finish,ite_true,followed_success]
  apply followed_error.mpr
  right
  refine ⟨final,(it.finish,.error err),?_,?_⟩
  · refine ⟨final,.error err,?_,rfl,rfl⟩
    apply followed_error.mpr
    left
    change evaluateValue δ r fallback _ _ _
    rw [← run_eval]
    exact failed
  · exact .done

end Checks.DestructuringAudit
