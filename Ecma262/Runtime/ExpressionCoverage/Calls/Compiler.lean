module

public import Ecma262.Runtime.ExpressionCoverage.Calls.Grammar
public import Ecma262.Runtime.ExpressionCoverage.Member.Common

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Calls
open Grammar ScriptSyntax LoopAudit SyntaxCoverage
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Direct (ctx : Context) (x : Node) : Prop where
  expressions : ∀ y ∈ x.children, ∀ k ∈ childKinds, Input ctx k y → Typed ctx y
  arguments : ∀ y ∈ x.children, Input ctx .Arguments y → ArgsReady ctx y
  templates : ∀ ts ρ xs, Node.production .TemplateLiteral ts ρ xs ∈ x.children →
    ρ .Tagged = true → Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs) →
      TemplateReady ctx (.production .TemplateLiteral ts ρ xs)

/-- AssignmentTargetType is defined on the enclosing CallExpression,
not the supplemental CallMemberExpression. Descent into that replacement
therefore requires translations of its own member and arguments. -/
structure Ready (ctx : Context) (x : Node) : Prop extends Direct ctx x where
  member : ∀ y ∈ x.children, Input ctx .CallMemberExpression y → Direct ctx y

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node} {ts us : Stream}
    {ρ : Env} {path : List Nat} {tail : Bool} {ps : List Piece} {e : Syntax.Expr}

theorem valid_child (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ levels)
    (mem : x ∈ xs) : Valid ctx x := by
  refine v.child mem ?_
  intro rest
  simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> cases x <;> rfl

theorem child (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ levels)
    (children : Direct ctx (.production k ts ρ xs)) (mem : x ∈ xs)
    (sub : j ∈ childKinds) (gen : Retained ctx.grammar j x) : Typed ctx x :=
  children.expressions x mem j sub ⟨gen,valid_child v m mem⟩

theorem args (v : Valid ctx (.production k ts ρ xs)) (m : k ∈ levels)
    (children : Direct ctx (.production k ts ρ xs)) (mem : x ∈ xs)
    (gen : Retained ctx.grammar .Arguments x) : ArgsReady ctx x :=
  children.arguments x mem ⟨gen,valid_child v m mem⟩

/-- In a call with further components, no operand is in tail position.
The outer call or template tag itself may still be a tail call. -/
theorem sequence (m : k ∈ levels) (multi : xs.length ≠ 1)
    (inputs : DeclarationAudit.childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok ps) :
    pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok ps := by
  have position (i : Nat) : Tail.child k xs i = false := by
    simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      simp only [Tail.child] <;> split <;> simp [multi]
  have notIf : (k == .IfStatement) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; contradiction
  simp only [pieces,position,Bool.and_false,notIf,Bool.false_eq_true,ite_false]
  exact inputs

inductive Plain : List Piece → Prop
  | pass : Plain [.expr a]
  | call : Plain [.expr a,.part (.arguments items)]
  | index : Plain [.expr a,.word [91],.expr b,.word [93]]
  | dot : Plain [.expr a,.word [46],.part name]
  | super : Plain [.word w,.part (.arguments items)]
  | importWords : Plain (.word w :: .word l :: .expr a :: rest)

theorem lower (m : k ∈ levels)
    (seq : pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok ps) (plain : Plain ps) :
    compile ctx.realm ctx.opts (.production k ts ρ xs) path ctx.cfg tail =
      dispatch ctx.realm ctx.cfg ctx.opts tail k ps := by
  simp only [levels,kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
      rw [seq]
    cases plain <;> rfl

theorem pass (done : compile ctx.realm ctx.opts x (0::path) ctx.cfg tail = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .CallExpression ts ρ [x]) path ctx.cfg tail =
      .ok (.expr e) := by
  refine Eq.trans (lower (by decide) ?_ (Plain.pass (a := e))) rfl
  unfold compile at done
  cases tail <;> simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil] <;> erw [done] <;> rfl

theorem tagged
    (seq : pieces ctx.realm ctx.opts .CallExpression xs path ctx.cfg tail =
      .ok [.expr e,.template loc literal subs]) :
    ∃ code, compile ctx.realm ctx.opts (.production .CallExpression ts ρ xs)
      path ctx.cfg tail = .ok (.expr {code}) := by
  refine ⟨.taggedTemplate e.code loc literal subs tail,?_⟩
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
    rw [seq]
  rfl

theorem terminal (word : spelling us = w) :
    DeclarationAudit.compile ctx.realm ctx.opts ctx.cfg path (.terminal us) = .ok (.word w) := by
  rw [DeclarationAudit.terminal,word]

end Ecma262.Runtime.ExpressionCoverage.Calls
