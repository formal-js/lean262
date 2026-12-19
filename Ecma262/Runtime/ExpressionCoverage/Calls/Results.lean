module

public import Ecma262.Runtime.ExpressionCoverage.Calls.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Calls
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (children_cons children_nil)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x y f a : Node} {ts us w dot l r : Stream} {ρ σ : Env}
    {xs : List Node} {path : List Nat} {tail : Bool} {t : Token} {sub : List Node}

/-- This is the result type of the supplemental grammar. Its target
classification belongs to the outer CallExpression. -/
def Invocation (ctx : Context) (x : Node) : Prop :=
  ∀ path tail, ∃ f items,
    compile ctx.realm ctx.opts x path ctx.cfg tail =
      .ok (.expr (CallAudit.translated ctx.realm ctx.cfg ctx.opts.legacyCallTargets tail f items))

theorem member (p : Input ctx .CallMemberExpression x) (children : Direct ctx x) :
    Invocation ctx x := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  cases grammar p (by decide) with
  | head callee argsGen =>
    intro path tail
    obtain ⟨fn,first,_⟩ := child p.valid (by decide) children (.head _) (by decide)
      callee (0::path) false
    obtain ⟨items,second⟩ := args p.valid (by decide) children (.tail _ (.head _)) argsGen (1::path)
    refine ⟨fn,items,?_⟩
    refine Eq.trans (lower (by decide) (sequence (by decide) (by simp) ?_) .call) rfl
    exact children_cons first (children_cons second children_nil)

theorem wrap
    (inner : Invocation ctx (.production .CallMemberExpression us σ xs)) :
    Typed ctx (.production .CallExpression ts ρ [.production .CallMemberExpression us σ xs]) := by
  intro path tail
  obtain ⟨fn,items,compiled⟩ := inner (0::path) tail
  refine ⟨_,pass compiled,?_,rfl,rfl⟩
  exact (CallAudit.static_target ts us ρ σ xs (.terminal [])).2.1.symm

theorem recursive (first : Typed ctx x)
    (second : ArgsReady ctx (.production .Arguments us σ xs)) :
    Typed ctx (.production .CallExpression ts ρ [x,.production .Arguments us σ xs]) := by
  intro path tail
  obtain ⟨fn,left,_⟩ := first (0::path) false
  obtain ⟨items,right⟩ := second (1::path)
  refine ⟨CallAudit.translated ctx.realm ctx.cfg ctx.opts.legacyCallTargets tail fn items,
    ?_,(CallAudit.static_target ts us ρ σ xs x).2.2.symm,rfl,rfl⟩
  refine Eq.trans (lower (by decide) (sequence (by decide) (by simp) ?_) .call) rfl
  exact children_cons left (children_cons right children_nil)

theorem super (word : spelling w = [115,117,112,101,114]) (ready : ArgsReady ctx a) :
    Typed ctx (.production .SuperCall ts ρ [.terminal w,a]) := by
  intro path tail
  obtain ⟨items,done⟩ := ready (1::path)
  refine ⟨LogicalAudit.valueExpr (.superCall items),
    ?_,rfl,rfl,rfl⟩
  refine Eq.trans (lower (by decide) (sequence (by decide) (by simp) ?_)
    (Plain.super (w := [115,117,112,101,114]) (items := items))) rfl
  exact children_cons (terminal word) (children_cons done children_nil)

theorem index (first : Typed ctx f) (lb : spelling l = [91])
    (key : Typed ctx (.production .Expression us σ xs)) (rb : spelling r = [93]) :
    Typed ctx (.production .CallExpression ts ρ
      [f,.terminal l,.production .Expression us σ xs,.terminal r]) := by
  intro path tail
  obtain ⟨fn,left,_⟩ := first (0::path) false
  obtain ⟨expr,right,_⟩ := key (2::path) false
  have parts := children_cons left (children_cons (terminal lb)
    (children_cons right (children_cons (terminal rb) children_nil)))
  have eq := lower (ctx := ctx) (k := .CallExpression) (ts := ts) (ρ := ρ) (tail := tail)
    (by decide) (sequence (by decide) (by simp) parts) .index
  exact ⟨_,eq,rfl,rfl,rfl⟩

theorem named (first : Typed ctx f) (mark : spelling dot = [46])
    (valid : Valid ctx (.token .IdentifierName t sub)) :
    Typed ctx (.production .CallExpression ts ρ [f,.terminal dot,.token .IdentifierName t sub]) := by
  intro path tail
  obtain ⟨fn,left,_⟩ := first (0::path) false
  obtain ⟨units,right⟩ := publicName valid (2::path) false
  have parts := children_cons left (children_cons (terminal mark) (children_cons right children_nil))
  have eq := lower (ctx := ctx) (k := .CallExpression) (ts := ts) (ρ := ρ) (tail := tail)
    (by decide) (sequence (by decide) (by simp) parts) .dot
  unfold Syntax.publicName at eq
  split at eq <;> exact ⟨_,eq,rfl,rfl,rfl⟩

theorem private_field (first : Typed ctx f) (mark : spelling dot = [46])
    (valid : Valid ctx (.token .PrivateIdentifier t sub)) :
    Typed ctx (.production .CallExpression ts ρ [f,.terminal dot,.token .PrivateIdentifier t sub]) := by
  intro path tail
  obtain ⟨fn,left,_⟩ := first (0::path) false
  obtain ⟨name,right⟩ := privateName valid (2::path) false
  have parts := children_cons left (children_cons (terminal mark) (children_cons right children_nil))
  have eq := lower (ctx := ctx) (k := .CallExpression) (ts := ts) (ρ := ρ) (tail := tail)
    (by decide) (sequence (by decide) (by simp) parts) .dot
  exact ⟨_,eq,rfl,rfl,rfl⟩

theorem template (first : Typed ctx f)
    (literal : TemplateReady ctx (.production .TemplateLiteral us σ xs)) :
    Typed ctx (.production .CallExpression ts ρ [f,.production .TemplateLiteral us σ xs]) := by
  intro path tail
  obtain ⟨fn,left,_⟩ := first (0::path) false
  obtain ⟨subs,right⟩ := literal (1::path)
  have parts := children_cons left (children_cons right children_nil)
  obtain ⟨run,eq⟩ := tagged (ctx := ctx) (ts := ts) (ρ := ρ) (tail := tail)
    (sequence (by decide) (by simp) parts)
  exact ⟨_,eq,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Calls
