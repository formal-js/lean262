module

public import Ecma262.Runtime.ModuleCoverage.Bindings.Wrappers
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Classes
open Grammar SourceCode ScriptSyntax ExpressionCoverage SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row project)
open DeclarationAudit (children_cons children_nil terminal)
open Expressions (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x : Node}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- Keep the production's own Default guard through refinement and
ASI, so the anonymous alternative cannot lose its export requirement. -/
theorem layout (p : Retained c .ClassDeclaration (.production .ClassDeclaration ts ρ xs)) :
    let args := [Argument.pass .Yield,.pass .Await]
    Row c [.word [99,108,97,115,115],.call .BindingIdentifier args,.call .ClassTail args] xs ∨
      ρ .Default = true ∧ Row c [.word [99,108,97,115,115],.call .ClassTail args] xs := by
  generalize eq : Node.production .ClassDeclaration ts ρ xs = y at p
  cases p with
  | make lic step mask =>
    obtain ⟨rule,mem,en,_,der,forest⟩ := lic
    have syn : LexicalAudit.syntactic .ClassDeclaration := rfl
    obtain ⟨row,one,f⟩ := fits der (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
    rw [forest] at f
    have generated : Row c row xs ∧ (∀ p b, (p,b) ∈ rule.conditions → ρ p = b) := by
      cases step with
      | unchanged =>
        rw [LegacyAudit.production] at eq
        cases eq
        exact ⟨project f (StatementAudit.unchanged _) _,en⟩
      | production below =>
        rw [LegacyAudit.production] at eq
        cases eq
        exact ⟨project f below _,en⟩
      | assignment _ _ bad => simp [Supplemental.assignmentContext] at bad
      | _ => contradiction
    change rule ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · change row ∈ [_] at one
      obtain rfl := List.mem_singleton.mp one
      exact .inl generated.1
    · change row ∈ [_] at one
      obtain rfl := List.mem_singleton.mp one
      exact .inr ⟨generated.2 _ _ (.head _),generated.1⟩

private theorem tails (ok : Accepted .module (sourceFeatures r opts) src n) (pos : Within n x)
    (children : ExpressionCoverage.Classes.Children (context r opts) x) :
    ExpressionCoverage.Classes.Tails (context r opts) x :=
  ExpressionCoverage.Classes.Ready.tails ⟨children,ExpressionCoverage.Classes.checked_at_site (CheckedTree.of_accepted ok) pos⟩

private theorem site (ok : Accepted .module (sourceFeatures r opts) src n) (pos : Within n x)
    (mem : Node.production .ClassTail ts ρ xs ∈ x.children)
    (gen : Retained (ModuleBody.cfg r) .ClassTail (.production .ClassTail ts ρ xs)) :
    ExpressionCoverage.Classes.Site (context r opts) x (.production .ClassTail ts ρ xs) := by
  obtain ⟨_,found⟩ := (pos.child mem).position
  exact ⟨ExpressionCoverage.Classes.called gen,Expressions.valid ok found,child mem,_,mem,rfl,[],.self⟩

/-- The class body is compiled at its actual child index. BoundNames
agrees with the mutable module binding also for an anonymous default,
whose external binding and internal class name are different. -/
theorem translation (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .ClassDeclaration ts ρ xs))
    (children : ExpressionCoverage.Classes.Children (context r opts) (.production .ClassDeclaration ts ρ xs))
    (path : List Nat) :
    let x := Node.production .ClassDeclaration ts ρ xs
    ∃ name h es, (name = none → ρ .Default = true) ∧
      boundNames x = .ok [name.getD syntheticDefault] ∧
      LoopAudit.compile r opts x path (ModuleBody.cfg r) false =
        .ok (.body (ClassAudit.body (ModuleBody.cfg r) x h es name)) ∧
      let tree := ClassAudit.syntaxTree r (ModuleBody.cfg r) x h es
      ClassAudit.Corresponds tree x ∧ tree.sourceFlags = {moduleGoal := true, annexB := r.browser} := by
  intro decl
  have parts := tails ok pos children
  have p := Expressions.input ok pos.choose_spec
  rcases layout p.generated with named|⟨enabled,anon⟩
  · cases named with | word _ more =>
    cases more with | call _ next =>
    cases next with | call gen z =>
    cases z
    obtain ⟨_,found⟩ := (pos.child (.tail _ (.head _))).position
    obtain ⟨name,names,binding⟩ := StatementAudit.BindingPatterns.identifier
      (Expressions.input ok found) rfl (.self _) (StatementAudit.BindingPatterns.aligned ok.parsed
      (pos.child (.tail _ (.head _))).position) (1::path)
    have loc := site ok pos (.tail _ (.tail _ (.head _))) gen
    obtain ⟨base,es,tail,same⟩ := parts _ _ _ (.tail _ (.tail _ (.head _))) loc (2::path)
    refine ⟨some name,base,es,by simp,names,?_,?_,rfl⟩
    · unfold decl
      rw [StatementAudit.Classes.assemble (r := r) (opts := opts) (nt := .ClassDeclaration) (cfg := ModuleBody.cfg r)
        (by decide) trivial (children_cons terminal (children_cons binding (children_cons tail children_nil)))]
      rfl
    · unfold decl
      apply ClassAudit.corresponds (n := some name)
      simp only [ClassAudit.kw,ClassAudit.bindingPiece,List.cons_append,List.nil_append,List.flatMap_cons,
        ClassAudit.project,List.flatMap_nil,List.append_nil,List.nil_append,← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]
  · cases anon with | word _ more =>
    cases more with | call gen z =>
    cases z
    have loc := site ok pos (.tail _ (.head _)) gen
    obtain ⟨base,es,tail,same⟩ := parts _ _ _ (.tail _ (.head _)) loc (1::path)
    refine ⟨none,base,es,fun _ => enabled,?_,?_,?_,rfl⟩
    · change (do
        unless ρ .Default && ([NT.ClassTail] == [NT.ClassTail]) do throw (.invalidTree (some .ClassDeclaration))
        return [syntheticDefault] : ModuleResult (List JSString)) = _
      rw [enabled]; rfl
    · unfold decl
      rw [StatementAudit.Classes.assemble (r := r) (opts := opts) (nt := .ClassDeclaration) (cfg := ModuleBody.cfg r)
        (by decide) trivial (children_cons terminal (children_cons tail children_nil))]
      rfl
    · unfold decl
      apply ClassAudit.corresponds (n := none)
      simp only [ClassAudit.kw,ClassAudit.bindingPiece,List.cons_append,List.nil_append,List.flatMap_cons,
        ClassAudit.project,List.flatMap_nil,List.append_nil,List.nil_append,← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]

end Ecma262.Runtime.ModuleCoverage.Classes
