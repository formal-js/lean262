module

public import Ecma262.Runtime.ModuleCoverage.Bindings.Wrappers
public import Ecma262.Runtime.ModuleCoverage.Operands
public import Ecma262.Runtime.StatementAudit.BlocksCore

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

open Grammar.Declarations
open StatementAudit.Bindings (VariableNames)
open DeclarationAudit (names lexicalBody Entries)
variable {items : BindingList} {kind : Declarations.Kind}

private theorem appendScope {more : BindingList} {comma : Grammar.Stream}
    (prev : VariableNames true (.production .VariableDeclarationList us σ xs) items)
    (last : boundNames (.production .VariableDeclaration vs τ ys) = .ok (names more)) :
    VariableNames true (.production .VariableDeclarationList ts ρ
      [.production .VariableDeclarationList us σ xs,.terminal comma,.production .VariableDeclaration vs τ ys])
      (items ++ more) := by
  intro _
  obtain ⟨ds,sc,eq⟩ := prev rfl
  refine ⟨ds ++ [.production .VariableDeclaration vs τ ys],?_,?_⟩
  · change (show Declarations.Result from do
      return (← scopes (.production .VariableDeclarationList us σ xs)).append
        (.same {variables := [.production .VariableDeclaration vs τ ys]})) = _
    rw [sc]
    rfl
  · simpa only [names,List.flatMap_append] using StatementAudit.names_append eq (Ecma262.Runtime.StatementAudit.ForLoops.one last)

/-- The var declarations leaving a module block keep their order and
multiplicity. Unlike lexical declarations a list can repeat a name. -/
theorem entries {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Bindings.Site r opts n top (.production .VariableDeclarationList ts ρ xs))
    (path : List Nat) :
    ∃ items, Entries r opts (ModuleBody.cfg r) path true (.production .VariableDeclarationList ts ρ xs) items ∧
      VariableNames true (.production .VariableDeclarationList ts ρ xs) items := by
  obtain ⟨row,m,h⟩ := StatementAudit.Bindings.projected (site.input ok).generated (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call _ tail =>
      cases tail
      obtain ⟨_,done⟩ := Bindings.entry (v := true) ok (site.child (.head _)) (0::path)
      exact ⟨_,done.single,fun _ => ⟨_,rfl,Ecma262.Runtime.StatementAudit.ForLoops.one done.bound⟩⟩
  · cases h with
    | call _ more =>
      cases more with
      | word _ more =>
        cases more with
        | call _ last =>
          cases last
          obtain ⟨_,prev,sc⟩ := entries ok (site.child (.head _)) (0::path)
          obtain ⟨_,last⟩ := Bindings.entry (v := true) ok
            (site.child (.tail _ (.tail _ (.head _)))) (2::path)
          exact ⟨_,prev.append last,appendScope sc last.bound⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem declarationSite (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x) (supply : Operands.Supply r opts x) : Bindings.Site r opts n x x :=
  ⟨loc,.self _,StatementAudit.BindingPatterns.Ready.of_smaller rfl
    (StatementAudit.BindingPatterns.aligned ok.parsed loc)
    (fun z h => supply z h.position)⟩


theorem variablePart (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts s.tree)
    (p : Focus c .StatementListItem y pos false s) (sym : s.tree.symbol = some .VariableStatement) :
    Part r opts (ModuleBody.cfg r) y s := by
  obtain ⟨_,_,_,leaf⟩ := p.actual sym
  have site := declarationSite ok loc supply
  rw [leaf] at site
  obtain ⟨_,_,_,_,_,rfl,word,_⟩ := StatementAudit.Bindings.var_shape (site.input ok).generated
  obtain ⟨items,code,scope⟩ := entries ok (site.child (.tail _ (.head _))) (1::s.path)
  refine ⟨ScriptSyntax.variables true items,?_,?_,rfl,rfl⟩
  · rw [leaf,p.not_tail rfl]
    exact (DeclarationAudit.compile_var word code).2
  · cases p.immediatePath (by decide) leaf
    exact StatementAudit.Blocks.variable_normal scope

theorem lexicalPart (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts s.tree)
    (p : Focus c .StatementListItem y pos false s) (sym : s.tree.symbol = some .LexicalDeclaration) :
    Part r opts (ModuleBody.cfg r) y s := by
  obtain ⟨_,_,_,_,rfl⟩ := StatementAudit.Bindings.lexical_wrapper p sym
  obtain ⟨_,_,_,leaf⟩ := p.actual sym
  have site := declarationSite ok loc supply
  rw [leaf] at site
  obtain ⟨kind,items,bound,run⟩ := Bindings.lexical ok site s.path
  unfold Part
  rw [leaf,p.not_tail rfl]
  exact ⟨lexicalBody true kind items,run,StatementAudit.Blocks.lexical_normal bound,rfl,rfl⟩

private theorem simple_input (form : StatementAudit.Simple k xs) (m : x ∈ xs)
    (tag : x.symbol = some .Expression) : ∃ ts ρ xs, x = .production .Expression ts ρ xs := by
  cases form <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  · cases m; contradiction
  · rcases m with rfl|rfl <;> contradiction
  · rcases m with rfl|rfl
    · exact ⟨_,_,_,rfl⟩
    · contradiction
  · rcases m with rfl|rfl|rfl
    · contradiction
    · exact ⟨_,_,_,rfl⟩
    · contradiction

theorem ordinaryPart (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n s.tree) (supply : Operands.Supply r opts s.tree)
    (p : Focus c .StatementListItem y pos false s) (origin : Origin c s.tree)
    (sym : s.tree.symbol = some k) (ordinary : StatementAudit.Blocks.Ordinary k s.tree) :
    Part r opts (ModuleBody.cfg r) y s := by
  rcases ordinary with simple|rfl|rfl
  · apply StatementAudit.Blocks.simple p origin sym simple
    obtain ⟨_,_,_,leaf⟩ := p.actual sym
    rw [leaf] at origin loc supply ⊢
    intro i child index tag
    have mem := List.mem_of_getElem? index
    obtain ⟨_,_,_,rfl⟩ := simple_input (origin.simple simple) mem tag
    obtain ⟨_,found⟩ := (loc.child mem).position
    have typed := (supply _ (ExpressionCoverage.child mem).position).typed
      (by decide) (by decide) (Expressions.input ok found)
    exact typed.expression _ _
  · exact variablePart ok loc supply p sym
  · exact lexicalPart ok loc supply p sym

end Ecma262.Runtime.ModuleCoverage.Blocks
