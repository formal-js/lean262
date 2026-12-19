module

public import Ecma262.Runtime.LegacyAudit.Scopes
public import Ecma262.Runtime.StrictMode.Traversal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar Grammar.SourceCode Grammar.LegacyFunctions StatementErrors AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Verified (n : Node) : Prop where
  localOk : ∃ cfg web caught, validStatementNode cfg web caught n = .ok ()
  arms : n.symbol = some .IfStatement → syntheticBlocks n = .ok ()

def Every (root : Node) := ∀ path node, occurrence root path = some node → Verified node

theorem Every.root (verified : Every n) : Verified n := verified [] n rfl

theorem Every.child {child : Node} (verified : Every n) (m : child ∈ n.children) : Every child := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
  intro path node found
  exact verified (i::path) node (by simp [occurrence,hi,found])

theorem atMode (found : occurrence n path = some node) (outer pending : Bool) :
    ∃ strict, StrictMode.atPath outer n path pending = some strict := AnnexC.atPath_of_occurrence found outer pending

theorem every (ok : Accepted .script f src n) : Every n := by
  have passes := ok.errors
  unfold check checkMode at passes
  have checked := ((sequence_ok _ _).mp passes).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  intro path node found
  obtain ⟨strict,query⟩ := atMode found
    (Entry.script.origin.initial n || (Entry.script.config f).moduleGoal || hasUseStrictDirective n)
    false
  have verified := checked_at statements found query
  rw [sequence_ok] at verified
  refine ⟨⟨_,_,_,verified.1⟩,fun h => ?_⟩
  have arm := verified.2
  rw [h] at arm
  exact arm

theorem Verified.block (ok : Verified n) (tag : n.symbol = some .Block ∨ n.symbol = some .CaseBlock) :
    Legal n := by
  obtain ⟨cfg,web,catchVars,checked⟩ := ok.localOk
  unfold validStatementNode at checked
  rcases tag with tag|tag <;> simp only [tag,validBlock] at checked
  all_goals
    cases h : lexicallyDeclaredNames n with
    | ok names => exact ⟨names,h⟩
    | error e => rw [h] at checked;contradiction

variable {xs : List Node} {nt : NT} {ts : Grammar.Stream} {ρ : Env}

private theorem missing (exclusion : ∀ x ∈ n.children, x.symbol ≠ some nt) :
    direct n nt = none := by
  simpa [direct,List.find?_eq_none] using exclusion

private theorem catch_names (ok : checkCatch caught (.production .Catch ts ρ xs) = .ok ())
    (shape : fits .Catch (xs.map Node.symbol) = true) (legacy : Bool) :
    Pass (restrictions legacy (.production .Catch ts ρ xs)) := by
  simp only [fits,Bool.or_eq_true,beq_iff_eq,List.map_eq_cons_iff,List.map_eq_nil_iff] at shape
  rcases shape with ⟨a,_,rfl,ha,b,_,rfl,hb,rfl⟩|
    ⟨a,_,rfl,ha,b,_,rfl,hb,c,_,rfl,hc,d,_,rfl,hd,e,_,rfl,he,rfl⟩
  · cases a <;> cases ha
    cases b <;> cases hb <;> exact ⟨_,rfl⟩
  · cases a <;> cases ha
    cases b <;> cases hb
    cases c <;> cases hc <;> cases e <;> cases he <;> try contradiction
    rename_i u σ children _ _ _
    cases h : boundNames (.production .CatchParameter u σ children) with
    | error err => simp only [checkCatch,h] at ok;contradiction
    | ok ns =>
      change Pass (if legacy && _ then (pure [] : ModuleResult (List JSString))
        else boundNames (.production .CatchParameter u σ children))
      split
      · exact ⟨_,rfl⟩
      exact ⟨_,h⟩

private theorem for_names (ok : checkIteration cfg web (.production .ForStatement ts ρ xs) = .ok ())
    (shape : fits .ForStatement (xs.map Node.symbol) = true) (legacy : Bool) :
    Pass (restrictions legacy (.production .ForStatement ts ρ xs)) := by
  let n := Node.production .ForStatement ts ρ xs
  have noneInit : direct n .Initializer = none := by
    apply missing
    simp [fits] at shape
    exact shape.2
  change checkIteration cfg web n = .ok () at ok
  unfold checkIteration at ok
  change Pass (restrictions legacy n)
  cases h : direct n .LexicalDeclaration with
  | none =>
    have tag : n.symbol = some .ForStatement := rfl
    simp only [restrictions,tag,show find n .LexicalDeclaration = none from h]
    exact ⟨_,rfl⟩
  | some header =>
    suffices need : Pass (boundNames header) by
      have tag : n.symbol = some .ForStatement := rfl
      simp only [restrictions,tag,show find n .LexicalDeclaration = some header from h]
      exact need
    cases bn : boundNames header with
    | ok ns => exact ⟨ns,rfl⟩
    | error err =>
      cases block : direct n .Statement with
      | none => simp only [n] at block ok; rw [block] at ok; contradiction
      | some body =>
        unfold n at block noneInit h ok
        simp only [block,noneInit,Node.symbol,h,bn,Option.isSome_none,Bool.false_eq_true,ite_false] at ok
        split at ok
        · contradiction
        cases hh : checkLexical header <;> rw [hh] at ok <;> contradiction

private theorem forIn_names (ok : checkIteration cfg web (.production .ForInOfStatement ts ρ xs) = .ok ())
    (shape : fits .ForInOfStatement (xs.map Node.symbol) = true) (legacy : Bool) :
    Pass (restrictions legacy (.production .ForInOfStatement ts ρ xs)) := by
  let n := Node.production .ForInOfStatement ts ρ xs
  change checkIteration cfg web n = .ok () at ok
  unfold checkIteration at ok
  change Pass (restrictions legacy n)
  cases h : direct n .ForDeclaration with
  | none =>
    have tag : n.symbol = some .ForInOfStatement := rfl
    simp only [restrictions,tag,show find n .ForDeclaration = none from h]
    exact ⟨_,rfl⟩
  | some header =>
    have noneInit : direct n .Initializer = none := by
      simp [fits] at shape
      rcases shape.2 with absent|other
      · exact missing absent
      · have miss : direct n .ForDeclaration = none := missing other
        rw [miss] at h; contradiction
    suffices need : Pass (boundNames header) by
      have tag : n.symbol = some .ForInOfStatement := rfl
      simp only [restrictions,tag,show find n .ForDeclaration = some header from h]
      exact need
    cases bn : boundNames header with
    | ok ns => exact ⟨ns,rfl⟩
    | error err =>
      cases block : direct n .Statement with
      | none => simp only [n] at block ok; rw [block] at ok; contradiction
      | some body =>
        unfold n at block noneInit h ok
        simp only [block,noneInit,Node.symbol,h,bn,Option.isSome_none,Bool.false_eq_true,ite_false] at ok
        split at ok <;> contradiction

theorem Verified.restricted (ok : Verified (.production nt ts ρ xs))
    (tag : nt = .Catch ∨ nt = .ForStatement ∨ nt = .ForInOfStatement)
    (shape : fits nt (xs.map Node.symbol) = true) (legacy : Bool) :
    Pass (restrictions legacy (.production nt ts ρ xs)) := by
  obtain ⟨cfg,web,caught,checked⟩ := ok.localOk
  rcases tag with rfl|rfl|rfl
  · exact catch_names (caught := caught) checked shape legacy
  · exact for_names (cfg := cfg) (web := web) checked shape legacy
  · exact forIn_names (cfg := cfg) (web := web) checked shape legacy

theorem crossing_safe (m : nt ∈ crossing) (shape : fits nt (xs.map Node.symbol) = true) :
    ∀ x ∈ xs, Safe x := by
  suffices all : (xs.map Node.symbol).all clear = true from
    fun x h => safe (List.all_eq_true.mp all _ (List.mem_map_of_mem h))
  unfold fits at shape
  split at shape <;> first
    | exact False.elim (show False from (by revert m; decide))
    | exact (Bool.and_eq_true_iff.mp shape).1
    | simpa only [List.contains_iff_mem.mpr m,Bool.not_true,Bool.false_or] using shape
    | simp only [Bool.or_eq_true,beq_iff_eq] at shape
      rcases shape with h|h <;> rw [h] <;> rfl

end Ecma262.Runtime.LegacyAudit
