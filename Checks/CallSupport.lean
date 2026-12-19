import Ecma262.Runtime.ExpressionCoverage.Calls
import Checks.AssignmentAudit
import Checks.SuperAudit

namespace Checks.CallSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Grammar.ASI ExpressionCoverage.Calls
open Checks.AssignmentAudit (replaceCall callMember)
open Checks.CallAudit (evalToken evalMember emptyArgs)
open Checks.ClassSyntax (lp rp)
open Checks.PatternAudit (thisT thisRhs rhs)
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

private theorem checked {ctx : Context} (d : Parse ctx.grammar nt als ts)
    (step : FullyRefines ctx.grammar (root d) t) (same : restoreSpans [] t = t)
    (mode : (ctx.cfg.strict || ctx.cfg.moduleGoal || hasUseStrictDirective t) = ctx.cfg.strict)
    (ok : validExpressions ctx.cfg ctx.web t = .ok ()) : Input ctx nt t := by
  refine ⟨same ▸ (Assignment.before_parse d).retained step.refines [],step.complete,?_⟩
  intro path y strict whereIs query
  simp only [validExpressions,ExpressionErrors.check,Supplemental.normalize_complete step.complete,
    step.complete,ite_true,mode] at ok
  have localOk := AnnexC.checked_at ok whereIs query
  split at localOk
  · exact ⟨by assumption,localOk⟩
  · contradiction

private def done (ctx : Context) (y : Node) : Prop :=
  match y.symbol with
  | none => True
  | some k =>
    if k = .Arguments then ArgsReady ctx y else
    if k = .CallMemberExpression then Direct ctx y else
    if k = .TemplateLiteral then TemplateReady ctx y else Typed ctx y

private theorem ready {ctx : Context} {x : Node} (h : ∀ y ∈ x.children, done ctx y) : Ready ctx x := by
  have tag {k : NT} {n : Node} (p : Input ctx k n) : n.symbol = some k := by
    obtain ⟨_,_,_,rfl⟩ := p.shape
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro y mem j kind p
    have demand := h y mem
    simp only [done,tag p] at demand
    simp only [childKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> exact demand
  · intro y mem p
    simpa only [done,tag p,ite_true] using h y mem
  · intro ts ρ xs mem _ p
    exact h _ mem
  · intro y mem p
    simpa [done,tag p] using h y mem

private theorem nilDone {ctx : Context} : ∀ y ∈ ([] : List Node), done ctx y := by simp

def ctx (r : Realm) : Context := ⟨r,{}, {}, {}⟩
variable (r : Realm)

def directEval : Parse {} .CallExpression [] [evalToken,lp,rp] := by
  iterate 2 firstRule [evalToken,lp,rp]
  exact evalMember (rest := [lp,rp]) (emptyArgs (rest := []) .done)

def resolved := replaceCall (root directEval)

theorem supplemental :
    fullyRefined (root directEval) = false ∧
    Input (ctx r) .CallExpression resolved ∧ Typed (ctx r) resolved := by
  have p : Input (ctx r) .CallExpression resolved :=
    checked directEval ⟨.callMember _ rfl callMember .unchanged,rfl⟩ rfl rfl rfl
  refine ⟨rfl,p,typed p (by decide) (ready ?_)⟩
  refine List.forall_mem_cons.mpr ⟨?_,nilDone⟩
  change Direct (ctx r) (root callMember)
  refine (ready ?_).toDirect
  refine List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,nilDone⟩⟩
  · intro path tail
    cases tail <;> exact ⟨Syntax.identifierExpr false (lit "eval").val,rfl,rfl,rfl,rfl⟩
  · intro path
    exact ⟨[],rfl⟩

def importToken : Token := {text := [105,109,112,111,114,116]}
def sep : Token := {text := [44]}
def importsTokens := [importToken,lp,thisT,sep,thisT,sep,rp]

def trailing : Parse {} .ImportCall [] importsTokens := by
  refine Derivation.call (part := importsTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.word rfl ?_)) rfl .done
  exact thisRhs (rest := [sep,thisT,sep,rp]) (.word rfl (thisRhs (rest := [sep,rp])
    (.take (.word rfl (.word rfl .done)))))

theorem with_options :
    let t := root trailing
    Input (ctx r) .ImportCall t ∧ Typed (ctx r) t ∧
      LoopAudit.compile r {} t [] {} true =
        .ok (.expr (LogicalAudit.valueExpr (.importCallWith rhs.code rhs.code))) := by
  have p : Input (ctx r) .ImportCall (root trailing) :=
    checked trailing ⟨.unchanged,rfl⟩ rfl rfl rfl
  refine ⟨p,typed p (by decide) (ready ?_),rfl⟩
  iterate 7 (refine List.forall_mem_cons.mpr ⟨?_,?_⟩; rotate_left)
  all_goals first | exact True.intro | exact nilDone | (intro path tail; cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩)

def strict (r : Realm) : Context := ⟨r,{},Checks.ModuleSyntax.cfg,Checks.ModuleSyntax.cfg⟩

theorem super_invocation :
    let t := root Checks.SuperAudit.invocation
    Input (strict r) .CallExpression t ∧ Typed (strict r) t := by
  have p : Input (strict r) .CallExpression (root Checks.SuperAudit.invocation) :=
    checked Checks.SuperAudit.invocation ⟨.unchanged,rfl⟩ rfl rfl rfl
  refine ⟨p,typed p (by decide) (ready ?_)⟩
  refine List.forall_mem_cons.mpr ⟨?_,nilDone⟩
  apply super (word := rfl)
  intro path
  exact ⟨[],rfl⟩

end Checks.CallSupport
