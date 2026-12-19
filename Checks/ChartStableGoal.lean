import Ecma262.Grammar.Chart.StableGoal
import Ecma262.Grammar.JSONScript.Lexical.First
import Checks.ChartProbes

namespace Checks.ChartStableGoal
open Ecma262 Ecma262.Grammar Chart ChartProbes

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

/-- Even an oracle that would always fail is skipped at these positions. -/
private def stop (c : Config) : GoalSelection.Ask Token c .Script [] [] :=
  fun t _ => .error t

theorem initial (c : Config) (src : Source) :
    (selectAt rfl [] true src (stop c)).map StableGoal.Selection.g = .ok .initial := by rfl

theorem ordinary (c : Config) (src : Source) (ok : StableGoal.stable src) :
    (selectAt rfl [] false src (stop c)).map StableGoal.Selection.g = .ok .div := by
  simp only [StableGoal.stable,Bool.and_eq_true,bne_iff_ne] at ok
  simp only [selectAt,ok.1,ok.2,Bool.false_eq_true,↓reduceDIte]
  rfl

theorem slash_error (c : Config) :
    (selectAt rfl [] false [47] (stop c)).map StableGoal.Selection.g =
      .error (Probes.sample .RegularExpressionLiteral false) := by rfl

theorem exterior_brace (c : Config) :
    (selectAt rfl [] false [125] (stop c)).map StableGoal.Selection.g = .ok .div := by rfl

/-- The quote token contains a backtick, as does its leading comment. -/
theorem embedded (c : Config) :
    let before : Stream := [⟨[123],false,[]⟩,⟨[34,96,34],false,[47,42,96,42,47]⟩,
      ⟨[59],false,[]⟩]
    let ask : GoalSelection.Ask Token c .Module [] before := fun t _ => .error t
    (selectAt rfl before false [125] ask).map StableGoal.Selection.g = .ok .div := by rfl

theorem after_template_head (c : Config) :
    let before : Stream := [⟨[96,36,123],false,[]⟩,⟨[48],false,[]⟩]
    let ask : GoalSelection.Ask Token c .Script [] before := fun t _ => .error t
    (selectAt rfl before false [125] ask).map StableGoal.Selection.g =
      .error (Probes.sample .TemplateMiddle false) := by rfl

/-- Each oracle accepts just one exact query with a witness in the
pinned grammar. Any redundant query would return an error. -/
private def throwOnly (c : Config) : GoalSelection.Ask Unit c .ThrowStatement [] [keyword] :=
  fun t test =>
    if wanted : test .other (some .RegularExpressionLiteral) then
      if eq : t = Probes.sample .RegularExpressionLiteral false then
        .ok (.isTrue ⟨.other,true,_,eq.symm ▸ restricted_regex c false,wanted,rfl⟩)
      else .error ()
    else .error ()

private def middleOnly (c : Config) : GoalSelection.Ask Unit c .TemplateSpans [] [] :=
  fun t test =>
    if wanted : test .other (some .TemplateMiddle) then
      if eq : t = Probes.sample .TemplateMiddle false then
        .ok (.isTrue ⟨.other,false,_,eq.symm ▸ middle c false [],wanted,rfl⟩)
      else .error ()
    else .error ()

theorem throw_regex (c : Config) :
    (selectAt rfl [keyword] false [47,97,47] (throwOnly c)).map StableGoal.Selection.g =
      .ok .regexp := by rfl

theorem middle_tail (c : Config) :
    (selectAt rfl [] false [125,36,123] (middleOnly c)).map StableGoal.Selection.g =
      .ok .divOrTail := by rfl

theorem divide (c : Config) :
    (selectAt rfl [] false [47,61] (askSpans c)).map StableGoal.Selection.g = .ok .div := by rfl

theorem right_brace (r : Bool) (rest : Source) :
    Longest {} (chooseGoal false r false) (125 :: rest) [125] rest :=
  StableGoal.transport (r := false) (t := false)
    (by intro h; exact False.elim ((by decide : (some 125 : Option CodePoint) ≠ some 47) h))
    (fun _ => rfl) (JSONScript.Lexical.right_brace rest).longest

private theorem unrestricted (goal : NT) (before : Stream) {src chunk rest : Source}
    (ok : StableGoal.stable src) (step : Longest {} .div src chunk rest) :
    ∃ r t, ASI.lexicalContext {} goal [] before false r t ∧
      Longest {} (chooseGoal false r t) src chunk rest := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context {} goal [] before false
  exact ⟨r,t,ctx,StableGoal.longest (first := false) (r := false) (t := false) ok step r t⟩

/-- The optimized certificate retains the actual LF on the following
semicolon and recovers a contextual scan with the same stream. -/
def line_semi (goal : NT) (before : Stream) :
    StableGoal.Result {} goal [] before false [] [10,59] :=
  let line := JSONScript.Lexical.whitespace (p := 10) (by decide) [59]
  let semi : JSONScript.Lexical.Emitted false [59] [] :=
    JSONScript.Lexical.mark (i := 7) (by decide) rfl (by decide) (by decide)
      (by intro h; contradiction) false
  .discard (unrestricted goal before rfl line.1) line.2
    (.emit false (unrestricted goal before rfl semi.longest) (fun h => by contradiction)
      semi.token (.eof false))

theorem retained (goal : NT) (before : Stream) :
    ∃ gs, ASI.Lexed {} goal [] before false [] gs [10,59] [⟨[59],true,[10]⟩] [false] :=
  (line_semi goal before).lexed

end Checks.ChartStableGoal
