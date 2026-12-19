module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Support
public import Ecma262.Runtime.ExpressionCoverage.Functions
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open StrictMode
open StatementAudit

variable {ctx : Context} {x y : Node} {k j : NT} {ts us : Grammar.Stream} {ρ σ : Env}
  {xs ys : List Node} {path : List Nat}

theorem noDirective (test : simple x = true) : hasUseStrictDirective x = false := by
  unfold simple at test
  split at test
  all_goals
    have shape := ordinary_iff.mp test
    cases shape <;> first | rfl | assumption

theorem Expressions.of_smaller (ih : Smaller ctx x) (pos : Within x y) : Expressions ctx y :=
  fun _ below => (ih _ (pos.below below)).typed (by decide) (by decide)

private theorem child_input (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ definitions)
    (mem : .production j us σ ys ∈ xs)
    (fresh : xs.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = false) :
    Input ctx j (.production j us σ ys) := by
  have vis : k ∈ visible := List.mem_append_right _ m
  refine ⟨retained_child p.generated vis mem,p.valid.child mem ?_⟩
  intro rest
  have eq : mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict ∧
      pendingArrow (.production k ts ρ xs) (.production j us σ ys) = false := by
    simp only [definitions,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
  have off : entersStrictFunction (.production k ts ρ xs) (.production j us σ ys) = false := by
    change (functionCode k j && xs.any (fun n => n.symbol.any isBody && hasUseStrictDirective n)) = false
    rw [fresh,Bool.and_false]
  simp [eq.1,eq.2,childStrict,off]

namespace Expression

open Functions
variable {d : Functions.Form}

def bodyKind (d : Functions.Form) : NT := if d.generator then
    (GeneratorDefinitionAudit.Kind.mk d.async false).body
  else if d.async then .AsyncFunctionBody else .FunctionBody

theorem body_kind (d : Functions.Form) : bodyKind d ∈ kinds := by
  unfold bodyKind
  cases d.async <;> cases d.generator <;> decide

theorem member (d : Functions.Form) : d.body ∈ d.node.children := by
  unfold Functions.Form.node
  simp [Node.children,Functions.Form.args]

theorem input (p : Input ctx d.kind d.node) (test : simple d.body = true) :
    Input ctx (bodyKind d) d.body := by
  refine child_input p ?_ (member d) ?_
  · unfold Functions.Form.kind Functions.goal
    cases d.async <;> cases d.generator <;> decide
  · have no := noDirective test
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
    all_goals
      simp [Functions.Form.args,Functions.Form.name,Functions.Form.parameters,
        ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]

theorem body (p : Input ctx d.kind d.node) (test : simple d.body = true)
    (expr : Expressions ctx d.body) (path : List Nat) : Functions.Body ctx d path := by
  have same : d.inner ctx.cfg = ctx.cfg := by
    simp [Functions.Form.inner,noDirective test]
  unfold Functions.Body
  rw [same]
  exact supported (input p test) (body_kind d) test expr (1::path) _

end Expression

namespace Declaration


open Hoistable
variable {d : Hoistable.Form}

def bodyKind (d : Hoistable.Form) : NT := if d.generator then
    (GeneratorDefinitionAudit.Kind.mk d.async true).body
  else if d.async then .AsyncFunctionBody else .FunctionBody

theorem body_kind (d : Hoistable.Form) : bodyKind d ∈ kinds := by
  unfold bodyKind
  cases d.async <;> cases d.generator <;> decide

theorem member (d : Hoistable.Form) : d.body ∈ d.node.children := by
  unfold Hoistable.Form.node
  simp [Node.children,Hoistable.Form.args]

theorem input (p : Input ctx d.kind d.node) (test : simple d.body = true) :
    Input ctx (bodyKind d) d.body := by
  refine child_input p ?_ (member d) ?_
  · unfold Hoistable.Form.kind Hoistable.goal
    cases d.async <;> cases d.generator <;> decide
  · have no := noDirective test
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    all_goals
      simp [Hoistable.Form.args,Hoistable.Form.name,Hoistable.Form.parameters,
        ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]

theorem body (p : Input ctx d.kind d.node) (test : simple d.body = true)
    (expr : Expressions ctx d.body) (path : List Nat) : Hoistable.BodyReady ctx.realm ctx.opts ctx.cfg path d := by
  have same : d.inner ctx.cfg = ctx.cfg := by
    simp [Hoistable.Form.inner,noDirective test]
  unfold Hoistable.BodyReady
  rw [same]
  exact supported (input p test) (body_kind d) test expr (1::path) _

end Declaration

namespace Braces
open ArrowAudit
open ParameterAudit (Frame)
variable {head params : Node} {l u : Grammar.Stream} {f : Frame}

theorem noDirective_block {async : Bool} (test : simple (f.node (blockGoal async)) = true) :
    hasUseStrictDirective (block async ts ρ l f u) = false := by
  have h := noDirective test
  cases async <;> exact h

theorem position
    (form : ArrowAudit.Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    Within x (f.node (blockGoal (k == .AsyncArrowFunction))) := by
  have mem : block (k == .AsyncArrowFunction) ts ρ l f u ∈ x.children := by
    cases form <;> simp [Node.children]
  exact ((child mem).position.child (.tail _ (.head _))).position

theorem input (p : Input ctx k x)
    (form : ArrowAudit.Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (test : simple (f.node (blockGoal (k == .AsyncArrowFunction))) = true) :
    Input ctx (blockGoal (k == .AsyncArrowFunction)) (f.node (blockGoal (k == .AsyncArrowFunction))) := by
  have mem : block (k == .AsyncArrowFunction) ts ρ l f u ∈ x.children := by
    cases form <;> simp [Node.children]
  refine ⟨Arrow.generatedBlock p form,?_⟩
  have fresh := form.strictMode.1.trans (noDirective_block test)
  have v : Valid ctx (block (k == .AsyncArrowFunction) ts ρ l f u) := by
    apply p.valid.child mem
    intro rest
    simp only [childStrict,fresh,Bool.false_and,Bool.or_false]
    cases form <;> cases ctx.cfg.strict <;> rfl
  refine v.child (.tail _ (.head _)) ?_
  intro rest; cases (k == .AsyncArrowFunction) <;> cases ctx.cfg.strict <;> rfl

theorem body (p : Input ctx k x)
    (form : ArrowAudit.Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (test : simple (f.node (blockGoal (k == .AsyncArrowFunction))) = true)
    (expr : Expressions ctx (f.node (blockGoal (k == .AsyncArrowFunction)))) (path : List Nat) :
    ∃ code, Arrow.Block ctx (ArrowAudit.inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u))
      path (k == .AsyncArrowFunction) (f.node (blockGoal (k == .AsyncArrowFunction))) code := by
  have same : ArrowAudit.inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u) = ctx.cfg := by
    simp [ArrowAudit.inner,noDirective_block test]
  rw [same]
  obtain ⟨_,done⟩ := compiled (input p form test) (by cases k == .AsyncArrowFunction <;> decide)
    test expr (1::1::path) (ctx.cfg.strict && !(k == .AsyncArrowFunction))
  exact ⟨_,done.translated,done.lexical,done.variables,done.freeBreak,done.freeContinue⟩

end Braces

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
