module

public import Ecma262.Grammar.StatementEarlyAuditCatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.StatementEarlyAudit
open SourceCode StatementErrors
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- A direct resource under a declaration. Statement children and all
initializers stop the search. In particular `{using x = y;}` inside a
case clause does not consume the clause's own lexical scope. -/
inductive DirectResource : Node → Prop
  | usingDecl (tag : n.symbol = some .UsingDeclaration ∨ n.symbol = some .AwaitUsingDeclaration) :
      DirectResource n
  | step (tag : n.symbol = some .StatementList ∨ n.symbol = some .StatementListItem ∨
      n.symbol = some .Declaration ∨ n.symbol = some .LexicalDeclaration)
      (edge : x ∈ n.children) (child : DirectResource x) : DirectResource n

private theorem resource_step (n : Node) : containsUsing n = true ↔
    (n.symbol = some .UsingDeclaration ∨ n.symbol = some .AwaitUsingDeclaration) ∨
    (n.symbol = some .StatementList ∨ n.symbol = some .StatementListItem ∨
      n.symbol = some .Declaration ∨ n.symbol = some .LexicalDeclaration) ∧
      ∃ x ∈ n.children, containsUsing x = true := by
  have once (step : Node → List Bool → Bool) :
      n.fold step = step n (n.children.map (Node.fold step)) := by
    cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
  unfold containsUsing
  rw [once]
  generalize n.children = xs
  generalize n.symbol = tag
  split <;> simp_all [List.any_map,Function.comp_def] <;> grind only

theorem resource (n : Node) : containsUsing n = true ↔ DirectResource n := by
  induction n using Supplemental.childrenInduction with
  | step n ih =>
    rw [resource_step]
    constructor
    · rintro (here|⟨tag,x,mem,yes⟩)
      · exact .usingDecl here
      · exact .step tag mem ((ih x mem).mp yes)
    · intro yes
      cases yes with
      | usingDecl here => exact .inl here
      | step tag mem sub => exact .inr ⟨tag,_,mem,(ih _ mem).mpr sub⟩

variable {tree n : Node} {entry : Entry} {f : Features} {src : Source} {strict : Bool}

theorem accepted_site (ok : Accepted entry f src tree)
    (site : Site (inherited (codeConfig entry f tree) tree) false tree strict n) :
    Local {entry.config f with strict} f.callTargets f.catchVariables n := by
  have tests := ok.errors
  have complete := ok.parsed.complete
  unfold check checkMode checkTreeMode at tests
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence] at tests
  exact (valid_statements complete _ _ _).mp tests.1.2.1 _ _ site

/-- Every function and static initialization block is a fresh boundary.
No ambient label or loop is available to close an unresolved jump. -/
theorem accepted_boundary (ok : Accepted entry f src tree)
    (site : Site (inherited (codeConfig entry f tree) tree) false tree strict n)
    (kind : boundary n.symbol = true) : ∀ q, closed q n :=
  ((accepted_site ok site).2.2 kind).1

theorem accepted_block (ok : Accepted entry f src tree)
    (site : Site (inherited (codeConfig entry f tree) tree) false tree strict n)
    (kind : n.symbol = some .Block ∨ n.symbol = some .CaseBlock) :
    BlockNames n (f.annexB && !(strict || (entry.config f).moduleGoal)) :=
  (block_node kind).mp (accepted_site ok site).1

theorem accepted_catch_names (ok : Accepted entry f src tree)
    (site : Site (inherited (codeConfig entry f tree) tree) false tree strict n)
    (kind : n.symbol = some .Catch) :
    CatchOK f.catchVariables n := by
  have localCheck := (accepted_site ok site).1
  unfold validStatementNode at localCheck
  rw [kind] at localCheck
  exact (catch_names _ _).mp localCheck

theorem no_resource (ok : Accepted entry f src tree)
    (site : Site (inherited (codeConfig entry f tree) tree) false tree strict n)
    (kind : n.symbol = some .CaseClause ∨ n.symbol = some .DefaultClause ∨
      n.symbol = some .ScriptBody) (list : direct n .StatementList = some rows) :
    ¬ DirectResource rows := by
  intro existsResource
  have localCheck := (accepted_site ok site).1
  unfold validStatementNode at localCheck
  rcases kind with kind|kind|kind <;>
    simp only [kind,list,Option.any_some,(resource _).mpr existsResource,ite_true] at localCheck <;>
      contradiction

/-- At the top of a script or eval, even non-strict Annex B code
applies the unrelaxed top-level scope rule to the script body. -/
theorem script_scope {ts us : Stream} {ρ σ : Env} {xs : List Node}
    (goal : entry.goal = .Script) (ok : Accepted entry f src
      (.production .Script ts ρ [.production .ScriptBody us σ xs])) :
    BlockNames (.production .ScriptBody us σ xs) false := by
  have top := ok.errors
  unfold check checkMode at top
  have passes := ((sequence _ _).mp top).2
  rw [← scope_names]
  cases entry with
  | module => contradiction
  | script => exact ((sequence _ _).mp passes).1
  | eval ctx => exact ((sequence _ _).mp passes).1

theorem module_scope {ts us : Stream} {ρ σ : Env} {xs : List Node}
    (ok : Accepted .module f src
      (.production .Module ts ρ [.production .ModuleBody us σ xs])) :
    BlockNames (.production .ModuleBody us σ xs) false := by
  let b := Node.production .ModuleBody us σ xs
  let t := Node.production .Module ts ρ [b]
  have checks := ok.errors
  unfold check checkMode at checks
  have top := ((sequence _ _).mp checks).2
  change (do
    let entries ← moduleSyntax t
    let lexical ← lexicallyDeclaredNames b
    let variables ← varDeclaredNames b
    unless entries.validNames lexical variables do throw .syntaxError
    if containsSymbol b (.terminal "super") || containsNonterminal b .NewTarget ||
        !allPrivateIdentifiersValid b [] then throw .syntaxError : ModuleResult Unit) = .ok () at top
  simp only [Bind.bind,Except.bind] at top
  split at top
  · contradiction
  split at top
  · contradiction
  split at top
  · contradiction
  split at top
  · rename_i valid
    simp only [ModuleSyntax.validNames,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
    obtain ⟨⟨⟨unique,off⟩,_⟩,_⟩ := valid
    exact ⟨_,by assumption,_,by assumption,by simpa [Separated] using off,.inl unique⟩
  · contradiction

theorem function_scope (ok : Accepted entry f src tree)
    (site : Site (entry.origin.initial tree) false tree strict n)
    (kind : n.symbol = some .FunctionBody) : BlockNames n false := by
  have tests := ok.errors
  have complete := ok.parsed.complete
  unfold check checkMode checkTreeMode at tests
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence] at tests
  have localCheck := (all_sites _ _ _).mp tests.1.2.2 _ _ site
  rw [kind] at localCheck
  exact (scope_names _).mp localCheck

end Ecma262.Grammar.StatementEarlyAudit
