module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Header
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Returns
public import Ecma262.Runtime.ExpressionCoverage.Functions.Module.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode StrictMode AnnexC ArrowAudit
open ParameterAudit (Frame)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {k : NT} {x n head params body : Node} {src : Source}
    {path addr : List Nat} {features : Features} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config}

private theorem labels_for {y : Node}
    (eq : ∀ q, Labels.inspect q x {} = Labels.inspect q y {}) :
    validLabelsFor cfg x = validLabelsFor cfg y := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,eq]

private theorem module_statements {async : Bool} {c : Config}
    (ok : Accepted .module features src n)
    (seen : Within n (f.node (blockGoal async)))
    (gen : Retained c (blockGoal async) (f.node (blockGoal async))) :
    validLabelsFor (Entry.module.config features) (f.node (blockGoal async)) = true ∧
      checkScope (f.node (blockGoal async)) = .ok () := by
  cases async
  · obtain ⟨_,found⟩ := seen
    exact ModuleStatic.statements ok found rfl
  · obtain ⟨g,children,_⟩ := async_block gen
    rcases f with ⟨t,env,xs⟩
    change xs = _ at children
    subst xs
    obtain ⟨_,found⟩ := seen.trans (z := g.node .FunctionBody) ⟨[0],rfl⟩
    have checks := ModuleStatic.statements ok found rfl
    refine ⟨?_,checks.2⟩
    rw [labels_for (y := g.node .FunctionBody) (by intro q; exact Bool.or_false _)]
    exact checks.1

private theorem module_block (p : Input ctx k x) (ok : Accepted .module features src n)
    (found : occurrence n addr = some x)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    let b := block (k == .AsyncArrowFunction) ts ρ l f u
    validLabelsFor (inner (Entry.module.config features) b) b = true ∧ checkScope b = .ok () := by
  let b := block (k == .AsyncArrowFunction) ts ρ l f u
  let v := f.node (blockGoal (k == .AsyncArrowFunction))
  have seen : Within n v := (show Within n x from ⟨_,found⟩).trans (FunctionBody.Braces.position form)
  have checks := module_statements ok seen (generatedBlock p form)
  have eq : ∀ q, Labels.inspect q b {} = Labels.inspect q v {} := by
    unfold b v
    intro q; cases k == .AsyncArrowFunction <;> exact Bool.or_false _
  refine ⟨(labels_for eq).trans (by rw [ArrowAudit.inner_of_strict _ rfl]; exact checks.1),?_⟩
  have same : checkScope b = checkScope v := by
    unfold b v; cases k == .AsyncArrowFunction <;> rfl
  exact same.trans checks.2

/-- A module enters strict mode before traversal begins. The module's
check at the arrow covers parameter restrictions and the check at the
underlying FunctionBody supplies scope and label validity. -/
theorem static_module (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .module features src n) (found : occurrence n addr = some x)
    (aligned : ctx.cfg = Entry.module.config features) : Static ctx x := by
  constructor
  · rw [aligned]
    have checked := ModuleStatic.outside ok found
    obtain ⟨_,_,_,rfl⟩ := p.shape
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact checked
  · intro j hd ps b sh
    have same : k = j := by
      have symbol : x.symbol = some k := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
      have target : x.symbol = some j := by cases sh <;> rfl
      exact Option.some.inj (symbol.symm.trans target)
    subst j
    rw [aligned]
    cases sh.bodyForm with
    | expr => cases k == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
    | block => exact module_block p ok found sh

theorem ready_module (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (operands : Operands ctx x) : Ready ctx x := by
  have strict := Option.some.inj (query.symm.trans (AnnexC.inherited found false))
  rw [strict] at aligned
  have mod : ctx.cfg.moduleGoal = true := by rw [aligned]; rfl
  have stat := static_module p m ok found aligned
  exact ⟨stat,
    fun _ _ _ _ form path => header_module ok found strict mod stat.checked form
      (operands.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => concise ih form,operands.braces⟩

theorem typed_module (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller ctx x) (yes : Returns.plain x = true) : Typed ctx x :=
  typed p m (ready_module p m ok found query aligned ih (Returns.operands p ih yes))

end Ecma262.Runtime.ExpressionCoverage.Arrow
