module

public import Ecma262.Runtime.ModuleCoverage.Blocks.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Blocks
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage (Within)
open StatementAudit (Focus Site Origin Direct Items)
open StatementAudit.Blocks (Normal Part Closed lex vars result)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r : Realm} {opts : Options} {src : Source} {c : Config}
    {n top x y : Node} {s : Site} {k : NT} {ts us vs a b : Grammar.Stream}
    {ρ σ τ : Env} {xs ys : List Node} {path pos : List Nat} {ps : List ScriptBody}

open LoopAudit
open StatementAudit.Blocks (legacy lower)

/-- A module block is always strict, including with browser extensions
enabled. Use the same legacy flag as the actual compiler. -/
theorem strictBlock (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production .Block us σ xs)) :
    accepted r opts (ModuleBody.cfg r) (.production .Block us σ xs) = .ok () ∧
      Grammar.LegacyFunctions.validBlock (.production .Block us σ xs)
        (legacy r (ModuleBody.cfg r)) = .ok true := by
  obtain ⟨_,found⟩ := loc
  have checked : accepted r opts (ModuleBody.cfg r) (.production .Block us σ xs) = .ok () := by
    simpa [accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures] using (AnnexC.module_at ok found).statement
  refine ⟨checked,?_⟩
  simp only [accepted,validStatementNode,Node.symbol,legacy,ModuleBody.cfg,Bool.true_or,
    Bool.not_true,Bool.and_false,Bool.false_and] at checked ⊢
  cases h : Grammar.LegacyFunctions.validBlock (.production .Block us σ xs) false with
  | error => rw [h] at checked; cases checked
  | ok b => cases b <;> rw [h] at checked <;> first | rfl | cases checked

private theorem lowerPieces {a b : List Nat} (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production .Block us σ xs)) (names : Normal (.production .Block us σ xs) ps)
    (input : pieces r opts .Block xs path (ModuleBody.cfg r) false = .ok ls)
    (children : (ls = [.word a,.word b] ∧ ps = []) ∨ ls = [.word a,.items ps,.word b]) :
    compile r opts (.production .Block us σ xs) path (ModuleBody.cfg r) false =
      .ok (.block (result (legacy r (ModuleBody.cfg r)) ps) (lex ps)) := by
  obtain ⟨checked,valid⟩ := strictBlock ok loc
  have done := lower valid names
  unfold accepted at checked
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [checked]; whnf; arg 2
    change pieces r opts .Block xs path (ModuleBody.cfg r) false
    rw [input]
  rcases children with ⟨rfl,rfl⟩|rfl
  · change checkBlockNode (.production .Block us σ xs) (legacy r (ModuleBody.cfg r))
      (block (legacy r (ModuleBody.cfg r)) []) = _
    unfold checkBlockNode
    rw [valid]
    exact done
  · change checkBlockNode (.production .Block us σ xs) (legacy r (ModuleBody.cfg r))
      (block (legacy r (ModuleBody.cfg r)) ps) = _
    unfold checkBlockNode
    rw [valid]
    exact done

theorem empty (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production .Block us σ [.terminal a,.terminal b])) :
    compile r opts (.production .Block us σ [.terminal a,.terminal b]) path (ModuleBody.cfg r) false =
      .ok (.block (result (legacy r (ModuleBody.cfg r)) []) (lex [])) :=
  lowerPieces ok loc Normal.empty (a := (Node.terminal a).text) (b := (Node.terminal b).text)
    (ls := [.word (Node.terminal a).text,.word (Node.terminal b).text]) rfl (.inl ⟨rfl,rfl⟩)

theorem body (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production .Block us σ [.terminal a,x,.terminal b]))
    (names : Normal (.production .Block us σ [.terminal a,x,.terminal b]) ps)
    (inner : compile r opts x (1::path) (ModuleBody.cfg r) false = .ok (.items ps)) :
    compile r opts (.production .Block us σ [.terminal a,x,.terminal b]) path (ModuleBody.cfg r) false =
      .ok (.block (result (legacy r (ModuleBody.cfg r)) ps) (lex ps)) := by
  have children : pieces r opts .Block [.terminal a,x,.terminal b] path (ModuleBody.cfg r) false =
      .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
    unfold compile at inner
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,Bool.false_and,show 0+1 = (1:Nat) from rfl,inner]
    rfl
  exact lowerPieces ok loc names children (.inr rfl)


private theorem children (step : Refines c (.production .BlockStatement ts ρ xs) y) :
    ∃ ys, y = .production .BlockStatement ts ρ ys ∧ RefinesChildren c xs ys := by
  cases step with
  | unchanged => exact ⟨_,rfl,StatementAudit.unchanged _⟩
  | production below => exact ⟨_,rfl,below⟩
  | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx

/-- Recover the raw block derivation before supplemental refinement.
The script-level return restriction is also inherited by ordinary
module items, even though their await and strictness flags differ. -/
theorem form (origin : Origin c s.tree) (tag : s.tree.symbol = some .BlockStatement) :
    ∃ ts ρ b, s.tree = .production .BlockStatement ts ρ [b] ∧
      StatementAudit.Blocks.Form c (Origin c) b := by
  obtain ⟨_,_,marks,raw,step,eq⟩ := origin
  rw [eq] at tag
  cases raw with
  | @licensed nt _ u suffix _ lic _ off =>
    have tag : nt = .BlockStatement := by cases step <;> exact Option.some.inj tag
    subst nt
    obtain ⟨r,m,_,_,d,forest⟩ := lic
    change r ∈ rulesBlockStatement at m
    cases List.mem_singleton.mp m
    generalize u ++ suffix = input at d forest
    cases d with
    | call member guard inside check done =>
      cases done
      rw [←forest] at step
      have rawForm := StatementAudit.Blocks.Form.raw ⟨_,member,guard,check,inside,rfl⟩ off
      obtain ⟨_,rfl,sub⟩ := children step
      cases sub with
      | cons child last =>
        cases last
        rw [eq]
        exact ⟨_,_,_,rfl,rawForm.restored child marks⟩

end Ecma262.Runtime.ModuleCoverage.Blocks
