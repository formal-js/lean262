import Ecma262.Runtime.ExpressionCoverage.Arrow
import Checks.Arrow
import Checks.AtomSupport
import Checks.TranslationAudit

namespace Checks.ArrowSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.ExpressionCoverage (Input Typed)
open Ecma262.Runtime.ArrowAudit
open Checks.AtomSupport (valid context input_of_parse)
open Checks.Arrow (lp rp arrow lb rb)
open Checks.Refinement (asyncToken thisToken)
open Checks.ParameterErrors (left right)
open Checks.TranslationAudit (asyncHead cover headSpan)

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

private theorem three {k : NT} {x h p b a t y : Node} (sh : Shape k x h p b)
    (slots : x.children = [a,t,y]) : h = a ∧ b = y := by
  cases sh <;> simp [Node.children] at slots
  all_goals exact ⟨slots.1,slots.2.2⟩

def empty := Grammar.ASI.restoreSpans [] Arrow.refinedTree

theorem ordinary (r : Realm) :
    Input (context r false) .ArrowFunction empty ∧ Typed (context r false) empty := by
  have p : Input (context r false) .ArrowFunction empty :=
    ⟨ExpressionCoverage.Primary.fromParse Arrow.actual Arrow.valid [],valid rfl rfl⟩
  let hd := empty.children[0]?.getD empty
  let tok := empty.children[1]?.getD empty
  let body := empty.children[2]?.getD empty
  have slots : empty.children = [hd,tok,body] := rfl
  refine ⟨p,ExpressionCoverage.Arrow.typed p (by decide) ⟨⟨rfl,?_⟩,?_,?_,?_⟩⟩
  · intro k h ps b sh
    rw [(three sh slots).2]
    exact ⟨rfl,rfl⟩
  · intro k h ps b sh path
    rw [(three sh slots).1,(three sh slots).2]
    exact ⟨⟨trivial,⟨trivial,trivial⟩,trivial,trivial⟩,trivial⟩
  · intro k h ps ts ρ es σ f sh
    have wrong := congrArg (fun n : Node => n.children.length) (three sh slots).2
    exact False.elim (by change 1 = 3 at wrong; contradiction)
  · intro k h ps ts ρ l f u sh _ path
    have same := congrArg (fun n : Node => n.children[1]?) (three sh slots).2
    let child := body.children[1]?.getD empty
    change some (f.node (blockGoal (k == .AsyncArrowFunction))) = some child at same
    have kid := Option.some.inj same
    rw [(three sh slots).2,kid]
    exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩

def coveredSpan := headSpan ++ [arrow,left,right]

/-- The regular grammar initially sees an empty object literal in a
call. The async arrow head reparses the same characters as a pattern. -/
def coveredParse : Parse {} .AsyncArrowFunction [] coveredSpan := by
  refine Derivation.call (part := coveredSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine cover (rest := [arrow,left,right]) (.noLT rfl (.word (t := arrow) rfl ?_))
  refine Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := right) rfl .done)
  iterate 2 refine Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .skip .done

def replacement := Node.production .AsyncArrowFunction coveredSpan (bindArgs {} (fun _ => false) [])
  [root asyncHead,.terminal [arrow],(root coveredParse).children[2]?.getD (root coveredParse)]

theorem covered_step : Refines {} (root coveredParse) replacement :=
  .asyncArrow _ rfl rfl asyncHead .unchanged .unchanged

def covered := Grammar.ASI.restoreSpans [] replacement

theorem covered_input (r : Realm) :
    Input (context r false) .AsyncArrowFunction covered :=
  ⟨ExpressionCoverage.Primary.fromParse coveredParse covered_step [],valid rfl rfl⟩

def yieldName : Token := {text := [121,105,101,108,100],leading := [32]}
def directSpan := [asyncToken,yieldName,arrow,thisToken]

def directParse : Parse {} .AsyncArrowFunction [] directSpan := by
  refine Derivation.call (part := directSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := asyncToken) rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [yieldName]) (ts := [arrow,thisToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · exact Derivation.call (part := [yieldName]) (ts := [arrow,thisToken]) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := yieldName) rfl .done) rfl .done
  · refine Derivation.call (part := [thisToken]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    iterate 21 refine Derivation.call (part := [thisToken]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .word (t := thisToken) rfl .done

def direct := Grammar.ASI.restoreSpans [] (root directParse)

theorem direct_input (r : Realm) :
    Input (context r false) .AsyncArrowFunction direct :=
  input_of_parse (ctx := context r false) directParse [] (valid rfl rfl)

theorem strict_yield_rejected (r : Realm) :
    ¬Input (context r true) .AsyncArrowFunction direct := by
  intro p
  have check := (p.valid.every [1,0] (direct.children[1]?.getD direct |>.children[0]?.getD direct)
    true rfl rfl).2
  contradiction

private theorem four {k : NT} {x h p b a w t y : Node} (sh : Shape k x h p b)
    (slots : x.children = [w,a,t,y]) : h = a ∧ b = y := by
  cases sh <;> simp [Node.children] at slots
  exact ⟨slots.2.1,slots.2.2.2⟩

theorem direct_expression (r : Realm) : Typed (context r false) direct := by
  let kw := direct.children[0]?.getD direct
  let hd := direct.children[1]?.getD direct
  let tok := direct.children[2]?.getD direct
  let body := direct.children[3]?.getD direct
  have slots : direct.children = [kw,hd,tok,body] := rfl
  refine ExpressionCoverage.Arrow.typed (direct_input r) (by decide) ⟨⟨rfl,?_⟩,?_,?_,?_⟩
  · intro k h ps b sh
    rw [(four sh slots).2]
    exact ⟨rfl,rfl⟩
  · intro k h ps b sh path
    rw [(four sh slots).1,(four sh slots).2]
    exact ⟨⟨⟨[121,105,101,108,100],by decide⟩,rfl,rfl⟩,trivial⟩
  · intro k h ps ts ρ es σ f sh _
    have same := congrArg (fun n : Node => (n.children[0]?.getD n).children[0]?) (four sh slots).2
    let rhs := (body.children[0]?.getD body).children[0]?.getD body
    change some (f.node .AssignmentExpression) = some rhs at same
    rw [Option.some.inj same]
    exact fun _ _ => ⟨({code := .this} : Syntax.Expr),rfl,rfl,rfl,rfl⟩
  · intro k h ps ts ρ l f u sh
    have wrong := congrArg (fun n : Node => n.children.length) (four sh slots).2
    exact False.elim (by change 3 = 1 at wrong; contradiction)

theorem covered_pattern (r : Realm) : Typed (context r false) covered := by
  let hd := covered.children[0]?.getD covered
  let tok := covered.children[1]?.getD covered
  let body := covered.children[2]?.getD covered
  have slots : covered.children = [hd,tok,body] := rfl
  refine ExpressionCoverage.Arrow.typed (covered_input r) (by decide) ⟨⟨rfl,?_⟩,?_,?_,?_⟩
  · intro k h ps b sh
    rw [(three sh slots).2]
    exact ⟨rfl,rfl⟩
  · intro k h ps b sh path
    rw [(three sh slots).1,(three sh slots).2]
    let pattern : IR.Pattern := .object false [] none
    exact ⟨trivial,⟨trivial,⟨⟨⟨⟨⟨⟨pattern,rfl,rfl⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩,
      trivial,trivial⟩,trivial⟩
  · intro k h ps ts ρ es σ f sh
    have wrong := congrArg (fun n : Node => n.children.length) (three sh slots).2
    exact False.elim (by change 1 = 3 at wrong; contradiction)
  · intro k h ps ts ρ l f u sh _ path
    have same := congrArg (fun n : Node => n.children[1]?) (three sh slots).2
    let child := body.children[1]?.getD covered
    change some (f.node (blockGoal (k == .AsyncArrowFunction))) = some child at same
    have kid := Option.some.inj same
    rw [(three sh slots).2,kid]
    exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩

theorem distinctions :
    ExpressionCoverage.Arrow.plain empty = true ∧
    ExpressionCoverage.Arrow.plain direct = true ∧
    ExpressionCoverage.Arrow.plain covered = false := ⟨rfl,rfl,rfl⟩

end Checks.ArrowSupport
