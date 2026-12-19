import Ecma262.Runtime.ExpressionCoverage.Yield
import Checks.AtomSupport
import Checks.PatternAudit

namespace Checks.YieldSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Checks.AtomSupport (context valid input_of_parse)
open Checks.ClassSyntax (MatchNT eqToken)
open Checks.PatternAudit (rhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def keyword : Token := {text := [121,105,101,108,100]}
def star : Token := {text := [42]}
def thisT : Token := {text := [116,104,105,115],leading := [32]}

def operand : MatchNT .AssignmentExpression [thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [thisT] leaving rest
  exact .word (t := thisT) rfl .done

def bare : Parse {} .YieldExpression [] [keyword] := by
  firstRule [keyword]
  exact .word (t := keyword) rfl .done

def direct : Parse {} .YieldExpression [] [keyword,thisT] := by
  refine Derivation.call (part := [keyword,thisT]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word (t := keyword) rfl (.noLT rfl (operand .done))

def delegated : Parse {} .YieldExpression [] [keyword,star,thisT] := by
  refine Derivation.call (part := [keyword,star,thisT]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact .word (t := keyword) rfl (.noLT rfl (.word (t := star) rfl (operand .done)))

def initial : Parse {} .Initializer [] [eqToken,thisT] := by
  firstRule [eqToken,thisT]
  exact .word (t := eqToken) rfl (operand .done)

/-- No YieldExpression can consume another token on the following
line, regardless of which AssignmentExpression could start there. -/
theorem no_line_break (c : Config) (args : List Argument) (first next : Token) (tail : Grammar.Stream)
    (line : next.lineBefore = true) :
    ¬ Nonempty (Parse c .YieldExpression args (first :: next :: tail)) := by
  rintro ⟨parse⟩
  obtain ⟨rule,m,⟨d⟩⟩ := Checks.ASI.topRule parse
  change rule ∈ rulesYieldExpression at m
  simp only [rulesYieldExpression,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases d with | word _ rest => cases rest
  all_goals
    cases d with
    | word _ rest => cases rest with | noLT same _ => simp [sameLine,line] at same

theorem typed (r : Realm) :
    Typed (context r true) (root bare) ∧ Typed (context r true) (root direct) ∧
    Typed (context r true) (root delegated) ∧
    (∀ path tail, (context r true).expression (root initial) path tail) := by
  have b : Input (context r true) .YieldExpression (root bare) :=
    input_of_parse (ctx := context r true) bare [] (valid rfl rfl)
  have d : Input (context r true) .YieldExpression (root direct) :=
    input_of_parse (ctx := context r true) direct [] (valid rfl rfl)
  have g : Input (context r true) .YieldExpression (root delegated) :=
    input_of_parse (ctx := context r true) delegated [] (valid rfl rfl)
  have i : Input (context r true) .Initializer (root initial) :=
    input_of_parse (ctx := context r true) initial [] (valid rfl rfl)
  refine ⟨Yield.typed b ?_,Yield.typed d ?_,Yield.typed g ?_,Yield.initializer i ?_⟩
  all_goals
    intro y mem p
    obtain ⟨_,_,_,rfl⟩ := p.shape
  · change _ ∈ [_] at mem
    cases List.mem_singleton.mp mem
  · change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · change _ ∈ [_,_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq <;> cases eq
    intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    intro path tail
    cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩

theorem programs (r : Realm) (path : List Nat) (tail : Bool) :
    let build (x : Node) := LoopAudit.compile r {} x path {strict := true} tail
    build (root bare) = .ok (.expr (Yield.result none false)) ∧
    build (root direct) = .ok (.expr (Yield.result (some rhs.code) false)) ∧
    build (root delegated) = .ok (.expr (Yield.result (some rhs.code) true)) ∧
    build (root initial) = .ok (.expr rhs) := by
  cases tail <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Checks.YieldSupport
