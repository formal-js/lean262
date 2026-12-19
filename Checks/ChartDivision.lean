import Ecma262.Grammar.Chart.StableGoal
import Ecma262.Grammar.Chart.Combined

namespace Checks.ChartDivision
open Ecma262 Ecma262.Grammar Chart ASI

/-- Every earlier certified operand still bypasses the probe. -/
theorem retains (last : before.getLast? = some p) (prev : Operands.Operand p) :
    Operands.divisionBefore before = true := by
  unfold Operands.divisionBefore
  rw [last]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.or_eq_true_iff.mpr (.inl prev), Bool.or_eq_true_iff.mpr (.inl ?_)⟩
  apply bne_iff_ne.mpr
  intro bad
  unfold Operands.Operand at prev
  rw [bad] at prev
  contradiction

/-- For a slash that bypasses the context probe, the computed goal agrees
exactly with every conclusive answer to that probe. This includes the
representative chosen for scanning, not just its set of longest matches. -/
theorem same_goal (syn : LexicalAudit.syntactic goal = true)
    (cert : Operands.divisionBefore before = true) (ask : GoalSelection.Ask ε c goal args before)
    (result : Decidable (permits c goal args before .RegularExpressionLiteral)) (rest : Source) :
    (selectAt syn before false (47::rest) ask).map StableGoal.Selection.g =
      .ok (chooseGoal false (@decide _ result) false) := by
  have off : @decide _ result = false := decide_eq_false (Operands.division_before syn cert)
  simp only [selectAt,Bool.false_eq_true,↓reduceDIte,List.head?_cons,cert,off]
  rfl

private def tok (s : String) : Token := ⟨s.toList.map (fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩), false, []⟩

/-- Deliberately stop at any probe, to detect both unnecessary requests
and a mistaken omission at control headers. -/
private def slash (c : Config) (tokens : List String) (rest : Source := []) : Except Unit Goal :=
  let before := tokens.map tok
  let ask : GoalSelection.Ask Unit c .Script [] before := fun _ _ => .error ()
  (selectAt rfl before false (47 :: rest) ask).map StableGoal.Selection.g

set_option maxRecDepth 8192

theorem bracket (c : Config) : slash c ["if","(","x","[","y","]"] [61] = .ok .div := by rfl

theorem call_after_if (c : Config) :
    slash c ["if","(","x",")","f","(","g","(","y",")",")"] = .ok .div := by rfl

theorem grouped (c : Config) : slash c ["(","(","x",")",")"] [61] = .ok .div := by rfl

theorem if_header (c : Config) :
    slash c ["if","(","f","(","\")\"",")",")"] = .error () := by rfl

theorem while_header (c : Config) :
    slash c ["while","(","(","x",")",")"] = .error () := by rfl

theorem with_header (c : Config) : slash c ["with","(","obj",")"] = .error () := by rfl

theorem for_header (c : Config) : slash c ["for","(",";",";",")"] = .error () := by rfl

theorem for_await (c : Config) :
    slash c ["for","await","(","x","of","f","(","y",")",")"] = .error () := by rfl

private def result (s : String) : Option Bool :=
  (Combined.read {annexB := true} .Script [] rfl (tok s).text 200000).toOption.map Option.isSome

#guard result "if (f(g(x))) /a/.test(x); x = f(x) / 2;" == some true
#guard result "async function f(){for await(x of y) /a/.test(x);}" == some true
#guard result "x = (a[0] / 2) / 3;" == some true
#guard result "x = (a[0]) / ;" == some false

end Checks.ChartDivision
