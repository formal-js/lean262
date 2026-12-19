module

public import Ecma262.Runtime.ExportAudit.Static
public import Ecma262.Grammar.Declarations

@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar

/-- The common BoundNames operation and the export-specific one differ
only in their input operation on declaration operands. The latter also
checks binding identifier restrictions at the point of decoding. -/
def Form.bound (child : Node → ModuleResult (List JSString)) : Form → ModuleResult (List JSString)
  | .fromModule .. | .localList .. => .ok []
  | .direct decl => child decl
  | .defaultDeclaration decl => do return addSyntheticDefault (← child decl)
  | .defaultExpression _ => .ok [syntheticDefault]

variable {tree : Node} {form : Form}

theorem Declaration.bound (shape : Declaration tree form) :
    boundNames tree = form.bound boundNames ∧
      exportBoundNames tree = form.bound declarationBoundNames := by
  cases shape with
  | fromModule clause | withAttributes clause => cases clause <;> exact ⟨rfl,rfl⟩
  | localList body => cases body <;> exact ⟨rfl,rfl⟩
  | direct tag | defaultDeclaration tag => rcases tag with rfl|rfl <;> exact ⟨rfl,rfl⟩
  | defaultExpression => exact ⟨rfl,rfl⟩

/-- No binding is created by a local export list, a re-export or an
export-star. The lexical source for a declaration is the whole export.
The declaration instantiated in the environment may be its child. -/
def Form.scope (origin : Node) : Form → Declarations.Result
  | .fromModule .. | .localList .. => .ok (.same {})
  | .direct d@(.production .VariableStatement ..) => Declarations.scopes d
  | .defaultDeclaration d@(.production .ClassDeclaration ..) => .ok (.same (.decl origin d))
  | .defaultDeclaration d | .direct d => do
    return .same (.decl origin (← declarationPart d))
  | .defaultExpression _ => .ok (.same (.decl origin origin))

theorem Declaration.scope (shape : Declaration tree form) :
    Declarations.scopes tree = form.scope tree := by
  cases shape with
  | fromModule clause | withAttributes clause => cases clause <;> rfl
  | localList body => cases body <;> rfl
  | direct tag | defaultDeclaration tag => rcases tag with rfl|rfl <;> rfl
  | defaultExpression => rfl

theorem Declaration.scope_lists (shape : Declaration tree form) {s : Declarations.Scopes}
    (scope : form.scope tree = .ok s) :
    lexicallyScopedDeclarations tree = .ok s.normal.lexical ∧
    varScopedDeclarations tree = .ok s.normal.variables ∧
    lexicallyDeclaredNames tree = Declarations.namesOf s.normal.lexicalSources ∧
    varDeclaredNames tree = Declarations.namesOf s.normal.variables := by
  unfold lexicallyScopedDeclarations varScopedDeclarations lexicallyDeclaredNames varDeclaredNames
  rw [shape.scope,scope]
  exact ⟨rfl,rfl,rfl,rfl⟩

def defaultPart (d : Node) : ModuleResult Node :=
  match d with
  | .production .ClassDeclaration .. => .ok d
  | _ => declarationPart d

theorem default_scope (shape : Declaration tree (.defaultDeclaration d))
    (child : boundNames d = .ok [name]) (part : defaultPart d = .ok decl) :
    lexicallyScopedDeclarations tree = .ok [decl] ∧
    lexicallyDeclaredNames tree = .ok (addSyntheticDefault [name]) ∧
    varDeclaredNames tree = .ok [] := by
  have scope : (Form.defaultDeclaration d).scope tree = .ok (.same (.decl tree decl)) := by
    cases shape with
    | defaultDeclaration tag =>
      rcases tag with rfl|rfl
      · unfold defaultPart at part
        simp only [Form.scope,part]
        rfl
      · cases part
        rfl
  obtain ⟨ds,_,lex,vars⟩ := shape.scope_lists scope
  refine ⟨ds,?_,vars⟩
  rw [lex]
  change (do return (← [tree].mapM boundNames).flatten : ModuleResult _) = _
  rw [List.mapM_cons,shape.bound.1,Form.bound,child]
  change Except.ok (addSyntheticDefault [name] ++ []) = _
  rw [List.append_nil]

theorem default_expression_scope (shape : Declaration tree (.defaultExpression expr)) :
    lexicallyScopedDeclarations tree = .ok [tree] ∧
    lexicallyDeclaredNames tree = .ok [syntheticDefault] ∧
    varDeclaredNames tree = .ok [] ∧ isConstantDeclaration tree = .ok false := by
  cases shape
  exact ⟨rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExportAudit
