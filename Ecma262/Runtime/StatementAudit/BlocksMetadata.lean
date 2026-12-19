module

public import Ecma262.Runtime.StatementAudit.BlocksNames
public import Ecma262.Runtime.StatementAudit.Bindings

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar SourceCode ScriptSyntax Declarations
open DeclarationAudit (names lexicalBody)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {ts us a b first semi : Stream}
    {ρ σ τ υ : Env} {xs ys : List Node} {items : BindingList} {strict : Bool}
    {kind : Declarations.Kind}

theorem variable_normal
    (sc : Bindings.VariableNames true (.production .VariableDeclarationList us σ ys) items) :
    Blocks.Normal (.production .StatementListItem a τ [.production .Statement b υ
      [.production .VariableStatement ts ρ
        [.terminal first,.production .VariableDeclarationList us σ ys,.terminal semi]]])
      [ScriptSyntax.variables strict items] := by
  obtain ⟨ds,eq,correct⟩ := sc rfl
  refine ⟨.same {variables := ds},?_,?_,?_⟩
  · change (show Declarations.Result from do
      return .same (← scopes (.production .VariableDeclarationList us σ ys)).normal.onlyVars) = _
    rw [eq]
    rfl
  · simp [Blocks.lex,blockNames,ScriptBody.list,blockDecls,blockFunctions,
      ScriptSyntax.variables,List.filterMap_map,Function.comp_def,Scopes.same,namesOf]
    rw [show items.filterMap (fun _ => (none : Option IR.BlockDecl)) = [] by simp [List.filterMap_eq_nil_iff]]
    rfl
  · change namesOf ds = _
    rw [correct]
    simp [Blocks.vars,blockVars,ScriptBody.list,ScriptSyntax.variables,names]
    clear sc correct
    induction items with
    | nil => rfl
    | cons a items ih => simp [IR.VarDecl.names,ih]

theorem lexical_normal (bound : boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items)) :
    Blocks.Normal (.production .StatementListItem a τ
      [.production .Declaration b υ [.production .LexicalDeclaration ts ρ xs]])
      [lexicalBody strict kind items] := by
  let decl := Node.production .Declaration b υ [.production .LexicalDeclaration ts ρ xs]
  have facts : boundNames decl = .ok (names items) := bound
  refine ⟨⟨.decl decl (.production .LexicalDeclaration ts ρ xs),.decl decl decl⟩,rfl,?_,rfl⟩
  change namesOf [decl] = _
  simp only [namesOf,List.mapM_cons,List.mapM_nil,facts,Bind.bind,Except.bind,pure,Except.pure,
    List.flatten_cons,List.flatten_nil,List.append_nil]
  simp [Blocks.lex,blockNames,ScriptBody.list,blockDecls,lexicalBody]

end Ecma262.Runtime.StatementAudit.Blocks
