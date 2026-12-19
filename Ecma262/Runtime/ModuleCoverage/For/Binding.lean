module

public import Ecma262.Runtime.ModuleCoverage.Blocks
public import Ecma262.Runtime.ModuleCoverage.Branches
public import Ecma262.Runtime.StatementAudit.ForLoopsCore

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.For
open Grammar SourceCode ScriptSyntax
open StatementAudit.ForLoops (Item projected details compileNodeOf)
open DeclarationAudit (children_cons children_nil)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r : Realm} {opts : Options} {n top : Node} {src : Source} {ts : Grammar.Stream}
    {ρ : Env} {xs : List Node} {path : List Nat} {legacy : Bool} {k : NT}

def Solved (r : Realm) (opts : Options) (path : List Nat) (legacy : Bool) (k : NT) (x : Node) :=
  ∃ p, LoopAudit.compile r opts x path (ModuleBody.cfg r) false = .ok p ∧
    Item r opts (ModuleBody.cfg r) legacy (ForOfAudit.role (.call k)) x p

theorem binding (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .ForBinding ts ρ xs)) :
    Solved r opts path legacy .ForBinding (.production .ForBinding ts ρ xs) := by
  obtain ⟨row,m,fit⟩ := projected (site.input ok).generated (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases fit with
    | call raw last =>
      cases last
      obtain ⟨name,bound,done⟩ := (site.child (.head _)).id ok (0::path)
      refine ⟨.name name,?_,.varName bound⟩
      exact compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)
  · cases fit with
    | call raw last =>
      cases last
      have sub := site.child (.head _)
      obtain ⟨pat,bound,done⟩ :=
        StatementAudit.BindingPatterns.patternWithin (sub.input ok) sub.here sub.ready (0::path)
      refine ⟨.pattern (.binding pat),?_,.varPattern bound⟩
      exact compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)

/-- The minus-Pattern grammar parameter of using/await using rules
out destructuring. Do not infer this just from the compiled code. -/
theorem bare (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .ForBinding ts ρ xs))
    (off : ρ .Pattern = false) (path : List Nat) :
    ∃ name, boundNames (.production .ForBinding ts ρ xs) = .ok [name] ∧
      LoopAudit.compile r opts (.production .ForBinding ts ρ xs) path (ModuleBody.cfg r) false =
        .ok (.name name) := by
  obtain ⟨_,_,fit,_,rule,mem,m,en⟩ := details (site.input ok).generated (by decide)
  change rule ∈ rulesForBinding at mem
  simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases List.mem_singleton.mp m
    cases fit with
    | call _ last =>
      cases last
      obtain ⟨name,bound,done⟩ := (site.child (.head _)).id ok (0::path)
      exact ⟨name,bound,compileNodeOf (nt := .ForBinding) (by decide) (children_cons done children_nil)⟩
  · have yes := en .Pattern true (.head _)
    rw [off] at yes
    contradiction

theorem vars (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .VariableDeclarationList ts ρ xs)) :
    Solved r opts path legacy .VariableDeclarationList (.production .VariableDeclarationList ts ρ xs) := by
  obtain ⟨_,entries,scope⟩ := Blocks.entries ok site path
  obtain ⟨ds,sc,names⟩ := scope rfl
  refine ⟨_,entries.compiled,.variables (vs := ds) sc ?_⟩
  rw [names]
  simp [ScriptSyntax.variables,DeclarationAudit.names,List.flatMap_map,IR.VarDecl.names]

theorem lexical (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .LexicalDeclaration ts ρ xs)) :
    Solved r opts path legacy .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs) := by
  obtain ⟨_,_,bound,done⟩ := Bindings.lexical ok site path
  refine ⟨_,done,.lexical ?_⟩
  simpa [DeclarationAudit.lexicalBody,Function.comp_def] using bound

end Ecma262.Runtime.ModuleCoverage.For
