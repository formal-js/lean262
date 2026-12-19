module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Sites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

private def wrappers := [NT.ForBinding,.ForDeclaration,.UsingDeclaration,.BreakStatement,
    .ContinueStatement,.ExpressionStatement,.ThrowStatement,.DebuggerStatement,.EmptyStatement,.Statement]

theorem details (p : Retained c nt (.production nt ts ρ xs)) (kind : nt ∈ wrappers) :
    ∃ row ∈ rows c nt, Row c row xs ∧ xs.map tag = row.map (symbol c ρ) ∧
      ∃ rule ∈ productions c nt, row ∈ forms rule.rhs ∧ ∀ p b, (p,b) ∈ rule.conditions → ρ p = b := by
  generalize he : Node.production nt ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic nt := by
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨rule,mem,en,_,d,eqRaw⟩ := lic
    obtain ⟨row,m,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
    rw [eqRaw] at h
    refine ⟨row,List.mem_flatMap.mpr ⟨rule,mem,m⟩,?_⟩
    cases step with
    | unchanged => rw [LegacyAudit.production] at he; cases he; exact ⟨Bindings.project h (unchanged _) _, (preserve_children h (unchanged _) _).1,rule,mem,m,en⟩
    | production below => rw [LegacyAudit.production] at he; cases he; exact ⟨Bindings.project h below _,(preserve_children h below _).1,rule,mem,m,en⟩
    | assignment _ _ context =>
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => simp [wrappers] at kind

theorem projected (p : Retained c nt (.production nt ts ρ xs)) (kind : nt ∈ wrappers) :
    ∃ row ∈ rows c nt, Row c row xs := by
  obtain ⟨row,m,h,_⟩ := details p kind
  exact ⟨row,m,h⟩

theorem compileNodeOf {ps : List Piece} (kind : nt ∈ [NT.ForBinding,.ForDeclaration,.Statement])
    (done : DeclarationAudit.childrenAt r opts cfg path 0 xs = .ok ps) :
    compile r opts (.production nt ts ρ xs) path cfg false =
      ScriptSyntax.production r cfg opts nt ps := by
  have parts : pieces r opts nt xs path cfg false = .ok ps := by
    have other : (nt == NT.IfStatement) = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl <;> rfl
    simp only [pieces,Bool.false_and,Bool.and_false,other,Bool.false_eq_true,ite_false]
    exact done
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts _ xs path cfg false
      rw [parts]
    rfl

open DeclarationAudit (children_cons children_nil)

theorem identifierItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (a : At r opts n path .BindingIdentifier (.production .BindingIdentifier ts ρ xs)) :
    Solved r opts n path legacy .BindingIdentifier (.production .BindingIdentifier ts ρ xs) := by
  obtain ⟨name,bound,done⟩ := BindingPatterns.identifier a.input (Bool.or_false _) a.whereIs
    (BindingPatterns.aligned ok.parsed (.self _)) path
  exact ⟨_,done,.id bound⟩

theorem bindingItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (a : At r opts n path .ForBinding (.production .ForBinding ts ρ xs)) :
    Solved r opts n path legacy .ForBinding (.production .ForBinding ts ρ xs) := by
  obtain ⟨row,m,fit⟩ := projected a.input.generated (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases fit with
    | call raw last =>
      cases last
      have sub := a.down (i := 0) (by decide) rfl raw
      obtain ⟨name,bound,done⟩ := BindingPatterns.identifier sub.input (Bool.or_false _) sub.whereIs
        (BindingPatterns.aligned ok.parsed (.self _)) (0::path)
      refine ⟨.name name,?_,.varName bound⟩
      exact compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)
  · cases fit with
    | call raw last =>
      cases last
      have sub := a.down (i := 0) (by decide) rfl raw
      obtain ⟨pat,bound,done⟩ := BindingPatterns.patternWithin sub.input sub.whereIs
        ⟨Bool.or_false _,BindingPatterns.aligned ok.parsed (.self _),
          fun _ below => clean.typed below.position (by decide) (by decide)⟩ (0::path)
      refine ⟨.pattern (.binding pat),?_,.varPattern bound⟩
      exact compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)

/-- In resource declarations Pattern is absent, so this is a BindingIdentifier.
The grammar guard is needed here, as ordinary declarations allow destructuring. -/
theorem bareBinding (ok : Accepted .script (sourceFeatures r opts) src n)
    (a : At r opts n path .ForBinding (.production .ForBinding ts ρ xs))
    (off : ρ .Pattern = false) :
    ∃ name, boundNames (.production .ForBinding ts ρ xs) = .ok [name] ∧
      compile r opts (.production .ForBinding ts ρ xs) path (config r (base r) n) false =
        .ok (.name name) := by
  obtain ⟨row,_,fit,_,rule,mem,m,en⟩ := details a.input.generated (by decide)
  change rule ∈ rulesForBinding at mem
  simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases List.mem_singleton.mp m
    cases fit with
    | call raw last =>
      cases last
      have sub := a.down (i := 0) (by decide) rfl raw
      obtain ⟨name,bound,done⟩ := BindingPatterns.identifier sub.input (Bool.or_false _) sub.whereIs
        (BindingPatterns.aligned ok.parsed (.self _)) (0::path)
      exact ⟨name,bound,compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)⟩
  · have yes := en .Pattern true (.head _)
    rw [off] at yes
    contradiction

end Ecma262.Runtime.StatementAudit.ForLoops
