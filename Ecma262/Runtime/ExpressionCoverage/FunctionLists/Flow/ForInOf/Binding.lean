module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Shape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

open ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)


theorem child_valid (v : Valid ctx (.production k ts ρ xs))
    (m : k ∈ [.ForInOfStatement,.ForBinding,.ForDeclaration])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine v.child mem ?_
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl

def SolvedChild (ctx : Context) (path : List Nat) (nt : NT) (x : Node) :=
  ∃ p, compile ctx.realm ctx.opts x path ctx.cfg false = .ok p ∧
    StatementAudit.ForLoops.Item ctx.realm ctx.opts ctx.cfg false (ForOfAudit.role (.call nt)) x p

private def wrappers := [NT.ForBinding,.ForDeclaration]

theorem details (p : Retained c nt (.production nt ts ρ xs)) (kind : nt ∈ wrappers) :
    ∃ row ∈ rows c nt, Row c row xs ∧ xs.map tag = row.map (symbol c ρ) ∧
      ∃ rule ∈ productions c nt, row ∈ forms rule.rhs ∧ ∀ p b, (p,b) ∈ rule.conditions → ρ p = b := by
  generalize he : Node.production nt ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic nt := by
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl <;> rfl
    obtain ⟨rule,mem,en,_,d,eqRaw⟩ := lic
    obtain ⟨row,m,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
    rw [eqRaw] at h
    refine ⟨row,List.mem_flatMap.mpr ⟨rule,mem,m⟩,?_⟩
    cases step with
    | unchanged => rw [LegacyAudit.production] at he; cases he; exact ⟨StatementAudit.Bindings.project h (StatementAudit.unchanged _) _, (StatementAudit.preserve_children h (StatementAudit.unchanged _) _).1,rule,mem,m,en⟩
    | production below => rw [LegacyAudit.production] at he; cases he; exact ⟨StatementAudit.Bindings.project h below _,(StatementAudit.preserve_children h below _).1,rule,mem,m,en⟩
    | assignment _ _ context =>
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl <;> simp [Supplemental.assignmentContext] at context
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

theorem bindingItem (s : ParameterOperands.Supply ctx root)
    (loc : Within root (.production .ForBinding ts ρ xs))
    (v : Valid ctx (.production .ForBinding ts ρ xs)) (path : List Nat) :
    SolvedChild ctx path .ForBinding (.production .ForBinding ts ρ xs) := by
  obtain ⟨row,m,fit⟩ := projected (s.grammar loc) (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases fit with
    | call raw last =>
      cases last
      have pos := (loc.child (.head _)).position
      have good := child_valid v (by decide) (.head _)
      obtain ⟨name,bound,done⟩ := StatementAudit.BindingPatterns.identifier ⟨raw,good⟩ s.strict pos s.agree (0::path)
      refine ⟨.name name,?_,.varName bound⟩
      exact compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForBinding) (by decide) (children_cons done children_nil)
  · cases fit with
    | call raw last =>
      cases last
      have pos := (loc.child (.head _)).position
      have good := child_valid v (by decide) (.head _)
      obtain ⟨pat,bound,done⟩ := StatementAudit.BindingPatterns.patternWithin ⟨raw,good⟩ pos
        (StatementAudit.BindingPatterns.Ready.of_smaller s.strict s.agree s.smaller) (0::path)
      refine ⟨.pattern (.binding pat),?_,.varPattern bound⟩
      exact compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForBinding) (by decide) (children_cons done children_nil)

/-- In resource declarations Pattern is absent, so this is a BindingIdentifier.
The grammar guard is needed here, as ordinary declarations allow destructuring. -/
theorem bareBinding (s : ParameterOperands.Supply ctx root)
    (loc : Within root (.production .ForBinding ts ρ xs))
    (v : Valid ctx (.production .ForBinding ts ρ xs)) (path : List Nat)
    (off : ρ .Pattern = false) :
    ∃ name, boundNames (.production .ForBinding ts ρ xs) = .ok [name] ∧
      compile ctx.realm ctx.opts (.production .ForBinding ts ρ xs) path ctx.cfg false =
        .ok (.name name) := by
  obtain ⟨row,_,fit,_,rule,mem,m,en⟩ := details (s.grammar loc) (by decide)
  change rule ∈ rulesForBinding at mem
  simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases List.mem_singleton.mp m
    cases fit with
    | call raw last =>
      cases last
      have pos := (loc.child (.head _)).position
      have good := child_valid v (by decide) (.head _)
      obtain ⟨name,bound,done⟩ := StatementAudit.BindingPatterns.identifier ⟨raw,good⟩ s.strict pos s.agree (0::path)
      exact ⟨name,bound,compileNodeOf (r := ctx.realm) (opts := ctx.opts) (cfg := ctx.cfg) (path := path) (nt := .ForBinding) (by decide) (children_cons done children_nil)⟩
  · have yes := en .Pattern true (.head _)
    rw [off] at yes
    contradiction



end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
