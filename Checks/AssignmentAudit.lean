import Ecma262.Runtime.AssignmentAudit
import Checks.CallAudit

namespace Checks.AssignmentAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Ecma262.Runtime.AssignmentAudit LogicalAudit ReferenceRecords
open Checks.ClassSyntax (MatchNT lp rp eqToken)
open Checks.CallAudit (evalToken evalMember evalCall evalRef)
open Checks.PatternAudit (thisRhs thisT rhs arrayLhs lb rb pattern replaceArray emptyPattern)
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def bare : MatchNT .LeftHandSideExpression [evalToken] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [evalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [evalToken] leaving rest
  exact evalMember (rest := rest) .done

def signs : Op → Source
  | .plain => [61]
  | .compound .mul => [42,61]
  | .compound .div => [47,61]
  | .compound .rem => [37,61]
  | .compound .add => [43,61]
  | .compound .sub => [45,61]
  | .compound .shl => [60,60,61]
  | .compound .shr => [62,62,61]
  | .compound .ushr => [62,62,62,61]
  | .compound .band => [38,61]
  | .compound .bxor => [94,61]
  | .compound .bor => [124,61]
  | .compound .pow => [42,42,61]
  | .logical .and => [38,38,61]
  | .logical .or => [124,124,61]
  | .logical .coalesce => [63,63,61]

def token (kind : Op) : Token := {text := signs kind}

theorem spelling_matches (kind : Op) : (token kind).text.map Fin.val = kind.word := by
  rcases kind with _|b|l
  · rfl
  · cases b <;> rfl
  · cases l <;> rfl

def inputOf (left : Grammar.Stream) (kind : Op) := left ++ [token kind,thisT]

local macro "tableRow" : tactic =>
  `(tactic| repeat' first | exact List.Mem.head _ | apply List.Mem.tail)

def parsed {left : Grammar.Stream} (lhs : MatchNT .LeftHandSideExpression left)
    (kind : Op) : Parse {} .AssignmentExpression [.on .In] (inputOf left kind) := by
  rw [← List.append_nil (inputOf left kind)]
  cases kind with
  | plain =>
    refine Derivation.call (g := productions {}) (nt := .AssignmentExpression)
      (part := inputOf left .plain) (ts := []) (r := row (.word [61]))
      (by tableRow) (by simp [row]) ?_ rfl .done
    rw [List.append_nil]
    exact lhs (rest := [token .plain,thisT]) (.word rfl (thisRhs (rest := []) .done))
  | logical l =>
    refine Derivation.call (g := productions {}) (nt := .AssignmentExpression)
      (part := inputOf left (.logical l)) (ts := [])
      (r := row (.word (Op.logical l).word)) (by cases l <;> tableRow) (by simp [row]) ?_ rfl .done
    rw [List.append_nil]
    exact lhs (rest := [token (.logical l),thisT])
      (.word (spelling_matches _) (thisRhs (rest := []) .done))
  | compound b =>
    refine Derivation.call (g := productions {}) (nt := .AssignmentExpression)
      (part := inputOf left (.compound b)) (ts := [])
      (r := row (.call .AssignmentOperator [])) (by tableRow) (by simp [row]) ?_ rfl .done
    rw [List.append_nil]
    refine lhs (rest := [token (.compound b),thisT]) ?_
    refine Derivation.call (g := productions {}) (nt := .AssignmentOperator)
      (part := [token (.compound b)]) (ts := [thisT])
      (r := ⟨[],[.word (Op.compound b).word],.always⟩) (by cases b <;> tableRow) (by simp)
      (.word (spelling_matches _) .done) rfl (thisRhs (rest := []) .done)

variable (r : Realm)

theorem all_stores (kind : Op) :
    let t := root (parsed bare kind)
    FullyRefines {} t t ∧
    compile r {} t [] {strict := true} true = .error .syntaxError ∧
    CompilesTo r {} {} [] true t (fun δ => identifierEffects δ r false (lit "eval") rhs kind) := by
  let x := Syntax.identifierExpr false (lit "eval").val
  have ready : FullyRefines {} (root (parsed bare kind)) (root (parsed bare kind)) := by
    refine ⟨.unchanged,?_⟩
    rcases kind with _|b|l
    · rfl
    · cases b <;> rfl
    · cases l <;> rfl
  refine ⟨ready,?_,valueExpr (kind.code x rhs),?_,rfl,rfl,by cases kind <;> rfl,?_⟩
  · rcases kind with _|b|l
    · rfl
    · cases b <;> rfl
    · cases l <;> rfl
  · rcases kind with _|b|l
    · rfl
    · cases b <;> rfl
    · cases l <;> rfl
  · intro δ h final out
    change run δ ((valueExpr (kind.code x rhs)).eval r) h final out ↔ _
    rw [Op.eval_code,value_result,program,identifier_effects (s := lit "eval") false rfl]


theorem array_assignment :
    let t := root (parsed arrayLhs .plain)
    let out := replaceArray t
    FullyRefines {} t out ∧
    CompilesTo r {} {} [] true out (fun δ => destructure δ r emptyPattern rhs) := by
  refine ⟨⟨?_,rfl⟩,{code := .destructure emptyPattern rhs.code},rfl,rfl,rfl,rfl,?_⟩
  · exact .assignment (nt := .AssignmentExpression) (before := []) _ rfl rfl pattern
      .unchanged (.cons .unchanged (.cons .unchanged .nil))
  · intro δ h final out
    change run δ (Destructuring.assignmentEvaluation r ⟨fun v => emptyPattern.denote r v none⟩
      (rhs.eval r)) h final out ↔ _
    rw [DestructuringAudit.assignment_expression]
    rcases out with err|(_|_) <;>
      simp [asOperand,destructure,followed_error,followed_ok,success]

theorem array_compound_rejected (b : BinaryOp) :
    compile r {} (root (parsed arrayLhs (.compound b))) [] {} false = .error .syntaxError := by
  cases b <;> rfl

def callMember : Parse {} .CallMemberExpression [.off .Yield,.off .Await] [evalToken,lp,rp] := by
  firstRule [evalToken,lp,rp]
  exact evalMember (rest := [lp,rp]) (Checks.CallAudit.emptyArgs (rest := []) .done)

def legacy : ScriptSyntax.Options := {legacyCallTargets := true}

def targetCall (r : Realm) : Syntax.Expr :=
  CallAudit.translated r {} true false (Syntax.identifierExpr false (lit "eval").val) []

def replaceCall (t : Node) : Node :=
  t.fold fun n kids =>
    match n with
    | .production .CallExpression ts ρ _ =>
      .production .CallExpression ts ρ [root callMember]
    | .production nt ts ρ _ => .production nt ts ρ kids
    | _ => n

private theorem profiles (P : Realm → Prop) (ordinary : P {r with browser := false})
    (browser : P {r with browser := true}) : P r := by
  have each : ∀ b : Bool, P {r with browser := b} := by
    intro b; cases b <;> assumption
  exact each r.browser

theorem call_refined :
    let t := root (parsed evalCall .plain)
    FullyRefines {} t (replaceCall t) := by
  refine ⟨.production (.cons (.production (.cons ?_ .nil)) (.cons .unchanged
    (.cons .unchanged .nil))),rfl⟩
  exact .callMember _ rfl callMember .unchanged

theorem logical_call_rejected (l : Logical) :
    compile r legacy (replaceCall (root (parsed evalCall (.logical l)))) [] {} true =
      .error .syntaxError := by
  apply profiles r (fun r => compile r legacy (replaceCall (root (parsed evalCall (.logical l))))
      [] {} true = .error .syntaxError) <;> cases l <;> rfl

/-- Even a direct eval with no actual arguments is evaluated before
the legacy target exception. The `this` RHS is never reached. -/
theorem direct_call_throws {δ : Dispatch} {h mid final : Heap} {env : EnvId}
    (resolve : Runs δ h evalRef mid (.ok (.ref ⟨.binding env (lit "eval"),false⟩)))
    (read : Runs δ mid (readOperand r (.ref ⟨.binding env (lit "eval"),false⟩)) final
      (.ok (.object r.evalFunction,.ref ⟨.binding env (lit "eval"),false⟩))) :
    ∃ expr : Syntax.Expr,
      compile r legacy (replaceCall (root (parsed evalCall .plain))) [] {} true =
        .ok (.expr expr) ∧
      Runs δ h (expr.eval r) final (.error (.fault .referenceError)) := by
  refine ⟨valueExpr (Op.plain.code (targetCall r) rhs),?_,?_⟩
  · apply profiles r (fun r => compile r legacy (replaceCall (root (parsed evalCall .plain)))
        [] {} true = .ok (.expr (valueExpr (Op.plain.code (targetCall r) rhs)))) <;> rfl
  change run δ ((valueExpr (Op.plain.code (targetCall r) rhs)).eval r) h final _
  rw [Op.eval_code,value_result]
  change Runs δ h (Op.plain.program _ _ _) final (.error _)
  have compat : (targetCall r).target = .webCompat := by
    simp [targetCall,CallAudit.translated,CallAudit.target]
  rw [legacy_error compat (by rw [compat]; rfl)]
  refine .inr ⟨.value .undefined,?_,rfl⟩
  change Runs δ h (CallAudit.evaluate r false false evalRef (argumentListEvaluation r [])) _ _
  apply Runs.bind_normal resolve
  apply Runs.bind_normal read
  simp only [CallAudit.resume,beq_self_eq_true]
  exact .done

end Checks.AssignmentAudit
