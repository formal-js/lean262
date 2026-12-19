module

public import Ecma262.Runtime.CallAudit.WebTargets
public import Ecma262.Runtime.ForOfAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.CallAudit.WebTargets
open Grammar ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {outer : Option EnvId} {e : Evaluation}
    {stmt : Statement} {it : IteratorRecord} {kind : IterationKind}
    {labels : List JSString} {wait : Option AwaitOp} {h f : Heap}
    {before : Value} {out : Outcome Completion}

/-- A web-compatible call target can reach at most one iterator step.
Iterator failure, exhaustion and the first provided item have different
outcomes. The call may still suspend or throw before its result is ignored. -/
def first (δ : Dispatch) (r : Realm) (e : Effect Operand) (it : IteratorRecord)
    (kind : IterationKind) (before : Value) : Effect Completion := fun h f out =>
  (∃ err, Runs δ h (forNext r it kind) f (.error err) ∧ out = .error err) ∨
  (Runs δ h (forNext r it kind) f (.ok none) ∧ out = .ok (.normal (some before))) ∨
  (∃ mid v result, Runs δ h (forNext r it kind) mid (.ok (some v)) ∧
    e mid f result ∧ out = .error (.fault .referenceError))

theorem trace_iff :
    ForOfAudit.Trace δ r outer (.reference e true) stmt it kind labels wait before h f out ↔
      first δ r (run δ e) it kind before h f out := by
  have realNext := @ForOfAudit.run_next δ r it kind
  unfold first
  change _ ↔ (∃ err, run δ _ _ _ _ ∧ _) ∨ (run δ _ _ _ _ ∧ _) ∨
    (∃ mid v result, run δ _ _ _ _ ∧ Runs δ mid e f result ∧ _)
  simp only [realNext]
  constructor
  · intro trace
    cases trace with
    | finish last =>
      rcases last with ⟨mid,_ | v,got,ran⟩ | ⟨_,_,eq⟩
      · obtain ⟨rfl,eq⟩ := ran
        cases eq
        exact .inr (.inl ⟨got,rfl⟩)
      · rcases ran with ⟨_,_,⟨_,_,_,_,eq⟩,_⟩ | ⟨_,_,eq⟩ <;> cases eq
      · cases eq
    | failed last =>
      rcases last with ⟨mid,_ | v,got,ran⟩ | ⟨_,bad,eq⟩
      · exact False.elim (by cases ran.2)
      · rcases ran with ⟨_,_,⟨_,_,_,_,eq⟩,_⟩ | ⟨_,⟨_,_,eval,rfl,eq⟩,done⟩
        · cases eq
        · cases eq
          cases done
          exact .inr (.inr ⟨_,_,_,got,eval,rfl⟩)
      · cases eq; exact .inl ⟨_,bad,rfl⟩
    | more step _ =>
      rcases step with ⟨mid,_ | v,got,ran⟩ | ⟨_,_,eq⟩
      · cases ran.2
      · rcases ran with ⟨_,_,⟨_,_,_,_,eq⟩,_⟩ | ⟨_,_,eq⟩ <;> cases eq
      · cases eq
  · rintro (⟨_,bad,rfl⟩ | ⟨done,rfl⟩ | ⟨_,_,_,got,eval,rfl⟩)
    · exact ForOfAudit.failed_next bad
    · exact ForOfAudit.exhausted done
    · exact ForOfAudit.web_exit got eval

theorem body_iff :
    Runs δ h (forInOfBody r (.reference e true) stmt it kind labels wait) f out ↔
      h.contexts.head?.isSome = true ∧ first δ r (run δ e) it kind .undefined h f out := by
  change run δ _ _ _ _ ↔ _
  rw [ForOfAudit.run_body,ForOfAudit.body]
  simp only [trace_iff,← exists_and_right,Option.isSome_iff_exists]


/-- When the RHS produces no iterator (the nullish for-in case),
the unlabelled break still passes through the enclosing loop. -/
def one (δ : Dispatch) (r : Realm) (lhs : Effect Operand) (rhs : Evaluation)
    (kind : IterationKind) : Effect Completion :=
  followed (ForOfAudit.head δ r [] rhs kind) fun
    | none => success (.breakLoop none none)
    | some it => fun h f out =>
      h.contexts.head?.isSome = true ∧ first δ r lhs it kind .undefined h f out

theorem loop (rhs : Evaluation) :
    ForOfAudit.execution δ r (.reference e true) rhs stmt kind labels wait =
      one δ r (run δ e) rhs kind := by
  unfold ForOfAudit.execution one
  congr 1
  funext result
  cases result with
  | none => rfl
  | some it =>
    funext h f out
    simp only [← ForOfAudit.run_body]
    exact propext body_iff

open ForOfAudit (Mode parts assembled)
open LoopAudit (wrapLabels labelledResult)
variable {c : Config} {x rhs : Syntax.Expr} {legacy : Bool} {s : ScriptBody}
    {items : List IR.Arg} {mode : Mode}

theorem labelled (enabled : (r.browser || legacy) && !c.strict) :
    run δ ((wrapLabels labels (assembled c mode
      (.ref (translated r c legacy false x items)) rhs s)).run r) =
      labelledResult labels (one δ r
        (valueResult (call δ r c.strict false (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items)))) (rhs.eval r)
        (mode.kind r)) := by
  have web : (translated r c legacy false x items).target = .webCompat :=
    ite_eq_left enabled
  rw [ForOfAudit.labelled, ForOfAudit.Lhs.target, web]
  change labelledResult _ (ForOfAudit.execution _ _ (.reference _ true) _ _ _ _ _) = _
  rw [loop]
  simp only [IR.Expr.denote_code,translated_eval, run_evaluate]

end Ecma262.Runtime.CallAudit.WebTargets
