import Checks.LoopAudit
import Ecma262.Runtime.WhileAudit

namespace Checks.WhileAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.WhileAudit Ecma262.Runtime.LoopAudit
open Checks.ClassSyntax (MatchNT binding semi className)
open Checks.ASI (lp rp whileTok doTok falsity doLoop doSource)
open Checks.LoopAudit (pre falseTest falseExpr)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable (r : Realm) {δ : Dispatch} {h final : Heap} {out : Outcome Completion}

def restored := Grammar.ASI.restoreSpans [false,false,false,false,false,false,true] (root doLoop)
theorem restored_span : restored.span = doSource := rfl

def guardExpr : Syntax.Expr := {code := .literal (.boolean false)}
def skipBody : ScriptBody := {code := .empty}

theorem pre_execution : SourceRuns δ r {} {} (root pre) [] [] h final out ↔
    ∃ raw, Finishes δ r falseTest emptyStatement [] .test .undefined h final raw ∧
      out = raw.map (normalize []) := by
  apply Layout.execution (e := guardExpr) (s := skipBody) (p := .test) (.pre rfl rfl rfl)
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩

theorem post_execution : SourceRuns δ r {} {} restored [] [] h final out ↔
    ∃ raw, Finishes δ r falseTest emptyStatement [] .body .undefined h final raw ∧
      out = raw.map (normalize []) := by
  apply Layout.execution (e := guardExpr) (s := skipBody) (p := .body) (.post rfl rfl rfl rfl rfl)
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩

def colon : Token := {text := [58]}
def brk : Token := {text := [98,114,101,97,107], leading := [32]}

def labelC : MatchNT .LabelIdentifier [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := binding) ?_ .done) rfl .done
  exact Checks.ASI.SourceCheck.letter 67 rfl .done

def jump : MatchNT .Statement [brk,binding,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [brk,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (by simp) ?_ rfl next
  refine Derivation.call (part := [brk,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word rfl (.noLT rfl (labelC (rest := semi :: rest) (.word rfl .done)))

def postTokens := [doTok,brk,binding,semi,whileTok,lp,falsity,rp,semi]

/-- C:do break C;while(false); -/
def labelled : Parse {} .LabelledStatement [] (binding :: colon :: postTokens) := by
  firstRule (binding :: colon :: postTokens)
  refine labelC (rest := colon :: postTokens) (.word rfl ?_)
  firstRule postTokens
  refine Derivation.call (part := postTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl .done
  iterate 3 firstRule postTokens
  exact .word rfl (jump (rest := [whileTok,lp,falsity,rp,semi]) (.word rfl (.word rfl
    (falseExpr (rest := [rp,semi]) (.word rfl (.word rfl .done))))))

def jumpBody : ScriptBody := {code := .break (some className)}

theorem labelled_tree :
    Embedded r {} {} false .body guardExpr jumpBody [] (root labelled) [className] := by
  exact .labelled rfl rfl (.chain (.inr (.inr rfl)) (.chain (.inr (.inl rfl)) (.chain (.inl rfl)
    (.base (.post rfl rfl rfl rfl rfl) rfl ⟨rfl,rfl⟩))))

theorem labelled_execution :
    (∃ script, compile r {} (root labelled) [] {} false = .ok (.body script) ∧
      Runs δ h (script.run r) final out) ↔ final = h ∧ out = .ok (.normal (some .undefined)) := by
  rw [(labelled_tree r).execution]
  constructor
  · rintro ⟨_,steps,rfl⟩
    cases steps with
    | bodyError failed => cases failed
    | advance body go _ => cases body;exact False.elim go
    | exit body _ =>
      cases body
      exact ⟨rfl,by simp [Except.map,normalize,Completion.updateEmpty]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,.exit .done (fun x => x),by simp [Except.map,normalize,Completion.updateEmpty]⟩

theorem falsy (body : Statement) (labels : List JSString) (v : Value) :
    Finishes δ r falseTest body labels .test v h final out ↔
      final = h ∧ out = .ok (.normal (some v)) := by
  constructor
  · intro steps
    cases steps with
    | evalError failed => cases failed
    | readError eval failed => cases eval; cases failed
    | done eval read _ => cases eval; cases read; exact ⟨rfl,rfl⟩
    | enter eval read go _ => cases eval; cases read; cases go
  · rintro ⟨rfl,rfl⟩
    exact .done .done .done rfl

theorem pre_result : SourceRuns δ r {} {} (root pre) [] [] h final out ↔
    final = h ∧ out = .ok (.normal (some .undefined)) := by
  rw [pre_execution]
  simp only [falsy]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem post_result : SourceRuns δ r {} {} restored [] [] h final out ↔
    final = h ∧ out = .ok (.normal (some .undefined)) := by
  rw [post_execution]
  constructor
  · rintro ⟨_,steps,rfl⟩
    cases steps with
    | bodyError failed => cases failed
    | exit body stop => cases body; exact False.elim (stop trivial)
    | advance body _ next =>
      cases body
      obtain ⟨rfl,rfl⟩ := (falsy _ _ _ _).mp next
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,.advance .done trivial (.done .done .done rfl),rfl⟩

theorem failed_read (body : Statement) (name : JSString) (strict : Bool) (labels : List JSString) :
    Runs δ h (whileLoop r (.done (.ref ⟨.unresolved name,strict⟩)) body labels) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := by
  rw [← show loop r (.done (.ref ⟨.unresolved name,strict⟩)) body .test =
    whileLoop r (.done (.ref ⟨.unresolved name,strict⟩)) body from rfl, runs_iff]
  constructor
  · intro steps
    cases steps with
    | evalError failed => cases failed
    | readError eval failed => cases eval; cases failed; exact ⟨rfl,rfl⟩
    | done eval read _ | enter eval read _ _ => cases eval; cases read
  · rintro ⟨rfl,rfl⟩
    exact .readError .done .done

theorem abrupt_test (failure : Abrupt) (name : JSString) :
    Runs δ h (loop r (.fail failure) (continueStatement (some name)) .body [name]) h
      (.error failure) :=
  runs_iff.mpr (.advance .done (List.mem_singleton.mpr rfl) (.evalError .done))

theorem matched_continue (v : Value) (name : JSString) :
    Runs δ h (loop r falseTest (.done (.continueLoop (some v) (some name))) .body [name]) h
      (.ok (.normal (some v))) :=
  runs_iff.mpr (.advance .done (List.mem_singleton.mpr rfl) (.done .done .done rfl))

theorem unmatched_continue (test : Evaluation) (name : JSString) (labels : List JSString)
    (outer : name ∉ labels) :
    Runs δ h (loop r test (continueStatement (some name)) .body labels) h
      (.ok (.continueLoop (some .undefined) (some name))) :=
  runs_iff.mpr (.exit .done outer)

theorem body_failure (test : Evaluation) (failure : Abrupt) (labels : List JSString) :
    Runs δ h (loop r test (.fail failure) .body labels) h (.error failure) :=
  runs_iff.mpr (.bodyError .done)

def trueTest : Evaluation := .done (.value (.boolean true))

/-- Before a second iteration, an empty jump uses the carried iteration
result. It need not be undefined. -/
theorem carried_break (v : Value) (labels : List JSString) (target : Option JSString) :
    Finishes δ r trueTest (breakStatement target) labels .test v h h
      (.ok (.breakLoop (some v) target)) :=
  .enter .done .done rfl (.exit .done (fun x => x))

/-- Both starting phases loop indefinitely when the guard stays true
and the body only supplies normal or matching continue completions. -/
theorem no_finite_run (p : Phase) (labels : List JSString) (c : Completion)
    (go : Advances labels c) :
    ¬ Runs δ h (loop r trueTest (.done c) p labels) final out := by
  rw [runs_iff]
  intro proof
  generalize Value.undefined = v at proof
  induction proof with
  | evalError failed | bodyError failed => cases failed
  | readError eval failed => cases eval; cases failed
  | done eval read stop => cases eval; cases read; cases stop
  | exit body stop => cases body; exact stop go
  | enter _ _ _ _ ih | advance _ _ _ ih => exact ih

end Checks.WhileAudit
