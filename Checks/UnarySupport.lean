import Ecma262.Runtime.ExpressionCoverage.Unary
import Checks.AtomSupport
import Checks.AssignmentAudit
import Checks.Refinement

namespace Checks.UnarySupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Grammar.ASI ExpressionCoverage.Unary
open Checks.AtomSupport (context valid input_of_parse)
open Checks.AssignmentAudit (bare)
open Checks.CallAudit (evalToken)
open Checks.Refinement (awaitCover awaitToken thisToken)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def del : Token := {text := [100,101,108,101,116,101]}
def inc : Token := {text := [43,43]}
def dec : Token := {text := [45,45]}

def deletion : Parse {} .UnaryExpression [] [del,evalToken] := by
  refine Derivation.call (part := [del,evalToken]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := del) rfl ?_) rfl .done
  iterate 2 firstRule [evalToken]
  exact bare .done

def before : Parse {} .UpdateExpression [] [inc,evalToken] := by
  refine Derivation.call (part := [inc,evalToken]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _))))
      (by simp) (.word (t := inc) rfl ?_) rfl .done
  iterate 2 firstRule [evalToken]
  exact bare .done

def after : Parse {} .UpdateExpression [] [evalToken,dec] := by
  refine Derivation.call (part := [evalToken,dec]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact bare (rest := [dec]) (.noLT rfl (.word rfl .done))

def rawAwait : Parse {} .UnaryExpression [.off .Yield,.on .Await] [awaitToken,thisToken] := by
  refine Derivation.call (part := [awaitToken,thisToken]) (ts := [])
    (r := ⟨[(.Await,true)],[.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
  prefixRule [awaitToken,thisToken] leaving []
  refine .word (t := awaitToken) rfl ?_
  iterate 6 firstRule [thisToken]
  exact .word (t := thisToken) rfl .done

def refined := Node.production .UnaryExpression [awaitToken,thisToken]
  (bindArgs {} (fun _ => false) [.off .Yield,.on .Await])
  [root (Grammar.Contains.coveredAwaitExpression awaitCover)]

theorem replaced :
    fullyRefined (root rawAwait) = false ∧ FullyRefines {} (root rawAwait) refined :=
  ⟨rfl,.awaitExpression _ rfl (Grammar.Contains.coveredAwaitExpression awaitCover) .unchanged,rfl⟩

theorem strict (web : Bool) :
    validExpressionNode true false web (root deletion) = false ∧
    validExpressionNode true false web (root before) = false ∧
    validExpressionNode true false web (root after) = false := ⟨rfl,rfl,rfl⟩


theorem support (r : Realm) :
    Typed (context r false) (root deletion) ∧
    Typed (context r false) (root before) ∧ Typed (context r false) (root after) := by
  have d : Input (context r false) .UnaryExpression (root deletion) :=
    input_of_parse (ctx := context r false) deletion [] (valid rfl rfl)
  have pre : Input (context r false) .UpdateExpression (root before) :=
    input_of_parse (ctx := context r false) before [] (valid rfl rfl)
  have post : Input (context r false) .UpdateExpression (root after) :=
    input_of_parse (ctx := context r false) after [] (valid rfl rfl)
  refine ⟨typed d (by decide) ?_,typed pre (by decide) ?_,typed post (by decide) ?_⟩
  all_goals
    intro y mem k _ p
    obtain ⟨_,_,_,rfl⟩ := p.shape
    change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    intro path tail
    cases tail <;> exact ⟨Syntax.identifierExpr false (lit "eval").val,rfl,rfl,rfl,rfl⟩


private theorem generated {c : Config} {k : NT} {args : List Argument} {ts : Grammar.Stream}
    (p : Parse c k args ts) {x : Node} (step : Refines c (root p) x) :
    StatementAudit.Bindings.Retained c k (restoreSpans [] x) := by
  cases p with
  | call m en sub check last =>
    cases last
    simp only [root,List.append_nil] at step
    exact .make ⟨_,m,en,check,sub,rfl⟩ step []

theorem await_this (r : Realm) : Typed (context r true) refined := by
  have p : Input (context r true) .UnaryExpression refined :=
    ⟨generated rawAwait replaced.2.refines, valid rfl rfl⟩
  refine typed p (by decide) ?_
  intro y mem k _ child
  change y ∈ [root (Grammar.Contains.coveredAwaitExpression awaitCover)] at mem
  cases List.mem_singleton.mp mem
  have tag : k = .AwaitExpression := by
    obtain ⟨_,_,_,eq⟩ := child.shape
    exact Option.some.inj (congrArg Node.symbol eq.symm)
  subst k
  apply typed_await child
  intro x mem j _ data
  obtain ⟨_,_,_,rfl⟩ := data.shape
  change _ ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq <;> cases eq
  intro path tail
  cases tail <;> exact ⟨Checks.PatternAudit.rhs,rfl,rfl,rfl,rfl⟩

end Checks.UnarySupport
