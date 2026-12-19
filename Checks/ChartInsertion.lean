import Ecma262.Grammar.Chart.Insertion
import Checks.ASIExamples

namespace Checks.ChartInsertion
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart
open Ecma262.Grammar.ASI
open Checks.ASI (debuggerStmt debuggerToken debugger_incomplete forLoop header forTok lp rp
  cont nextYield restricted_continue)
open Checks.ASIExamples (a b c assign nlInc incScript incSite incomplete)
open Checks.ASIExamples.Blocks (lb rb one two three script)

def result {P : Prop} (x : Except ε (Decidable P)) : Option Bool :=
  x.toOption.map fun decision => @decide P decision

theorem exact_result {x : Except ε (Decidable P)} (checked : result x = some b') :
    b' = true ↔ P := by
  cases x with
  | error => cases checked
  | ok answer =>
    cases answer with
    | isTrue yes => cases checked; exact iff_of_true rfl yes
    | isFalse no => cases checked; exact iff_of_false (by intro h; cases h) no

/-- A success always includes the checked semicolon roles and the exact
original token sequence, including trivia. -/
theorem accepted (d : Parse cfg goal args tokens) (tests : PrefixTests cfg goal args ε)
    (checked : result (insertions tests original mask d) = some true) :
    written mask tokens = original ∧ ∀ i : Nat, mask[i]? = some true →
      (roles .other d)[i]? ≠ some .emptyStatement ∧ (roles .other d)[i]? ≠ some .forSeparator := by
  have evidence := (exact_result checked).mp rfl
  exact ⟨evidence.restore,fun _ => evidence.protected⟩

/-- Supply no queries unless a test installs a proof below. -/
private def missing (goal : NT) : PrefixTests {} goal [] Unit where
  allowed _ _ _ := .error ()
  preserves _ _ := .error ()
  restricted _ _ _ := .error ()
  atSemi _ _ _ := .error ()
  whole _ := .error ()

private def debugTests : PrefixTests {} .DebuggerStatement [] Unit :=
  {missing .DebuggerStatement with
    whole := fun ts =>
      if matchInput : ts = [debuggerToken] then
        .ok (.isFalse (by rw [matchInput]; exact debugger_incomplete))
      else if complete : ts = [debuggerToken,semi] then
        .ok (.isTrue (by rw [complete]; exact ⟨debuggerStmt⟩))
      else .error ()}

#guard result (Insertion.check debugTests [] [] [] [] []) == some true
#guard result (Insertion.check debugTests [] [debuggerToken,semi] [debuggerToken,semi,semi]
  [false,false,true] [.other,.other,.other]) == some false
#guard result (insertions debugTests [debuggerToken] [false,true] debuggerStmt) == some true
#guard result (insertions (missing _) [debuggerToken] [false,true] debuggerStmt) == none
#guard result (insertions (missing _) [debuggerToken,semi] [false,false] debuggerStmt) == some true
#guard result (insertions debugTests [debuggerToken] [false,false] debuggerStmt) == some false
#guard result (insertions debugTests [debuggerToken] [false] debuggerStmt) == some false
#guard result (insertions debugTests [debuggerToken] [true,true] debuggerStmt) == some false
#guard result (insertions debugTests [{debuggerToken with leading := [32]}] [false,true]
  debuggerStmt) == some false

-- Neither header separator nor the loop's empty statement may be synthesized.
#guard result (insertions (missing _) header [false,false,false,false,false,false] forLoop) == some true
#guard result (insertions (missing _) [forTok,lp,semi,rp,semi]
  [false,false,true,false,false,false] forLoop) == some false
#guard result (insertions (missing _) [forTok,lp,semi,semi,rp]
  [false,false,false,false,false,true] forLoop) == some false

private def continueTests : PrefixTests {} .ContinueStatement [] Unit :=
  {missing .ContinueStatement with
    restricted := fun ts t rest =>
      if hit : ts = [cont] ∧ t = nextYield then
        .ok (.isTrue (by rw [hit.1,hit.2]; exact restricted_continue rest))
      else .error ()
    atSemi := fun ts rest role =>
      if hit : ts = [cont] ∧ role = .other then
        .ok (.isTrue (by
          rw [hit.1,hit.2]
          refine Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
          exact .prior (part := [cont]) (suffix := []) ⟨.word rfl .done⟩ (.word rfl)))
      else .error ()}

#guard result (Insertion.mustInsert continueTests [cont] nextYield []) == some true
#guard result (Insertion.check continueTests [] [cont,nextYield] [cont,nextYield]
  [false,false] [.other,.other]) == some false
#guard result (Insertion.beforeToken continueTests [cont] nextYield [] .other) == some true
#guard result (Insertion.beforeToken continueTests [cont] nextYield [] .forSeparator) == some false

/-- These examples supply actual impossibility proofs for the two offending
tokens and the incomplete EOF prefixes. A missing allowed-query answer
does not prevent independent evidence for the restricted ++ site. -/
private def scriptTests : PrefixTests {} .Script [] Unit :=
  {missing .Script with
    preserves := fun ts t =>
      if active : LexicalDeterminism.across ts t then .error ()
      else .ok (.isTrue (fun h => (active h).elim))
    allowed := fun ts t _ =>
      if x : ts = [lb,one] ∧ t = two then
        .ok (.isFalse (by rw [x.1,x.2]; exact Examples.Block.secondOffends rfl rfl rfl))
      else if x : ts = [lb,one,semi,two] ∧ t = rb then
        .ok (.isFalse (by rw [x.1,x.2]; exact Examples.Block.braceOffends rfl rfl rfl rfl))
      else .error ()
    restricted := fun ts t rest =>
      if x : ts = [a,assign,b] ∧ t = nlInc then
        .ok (.isTrue (by rw [x.1,x.2]; exact incSite rest))
      else .error ()
    whole := fun ts =>
      if x : ts = [lb,one,semi,two,semi,rb,three] then
        .ok (.isFalse (by rw [x]; exact incomplete (by decide) rfl))
      else if x : ts = [a,assign,b,semi,nlInc,c] then
        .ok (.isFalse (by rw [x]; exact incomplete (by decide) rfl))
      else .error ()}

#guard result (insertions scriptTests [lb,one,two,rb,three]
  [false,false,true,false,true,false,false,true] script) == some true
#guard result (insertions scriptTests [a,assign,b,nlInc,c]
  [false,false,false,true,false,false,true] incScript) == some true

end Checks.ChartInsertion
