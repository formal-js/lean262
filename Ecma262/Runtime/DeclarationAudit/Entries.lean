module

public import Ecma262.Runtime.DeclarationAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar ScriptSyntax

def entryNT (variableDecl : Bool) := if variableDecl then NT.VariableDeclaration else .LexicalBinding
def listNT (variableDecl : Bool) :=
  if variableDecl then NT.VariableDeclarationList else .BindingList

/-- Keep the syntax attributes with the compiler output. A var list has
no missing-initializer restriction, even if it repeats a bound name. -/
structure Entries (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (variableDecl : Bool) (node : Node) (xs : BindingList) : Prop where
  compiled : compile r opts cfg path node = .ok (.bindings xs)
  bound : boundNames node = .ok (names xs)
  absent : variableDecl = false → StatementErrors.missingInitializer node = missing xs

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
  {varDecl : Bool} {span a b comma : Stream} {ρ σ τ : Env} {as' bs : List Node}
  {name : JSString} {x : Syntax.Expr} {p : IR.Pattern} {xs ys : BindingList}

theorem Entries.attributes (xs' : Entries r opts cfg path false node xs) : Attributes node xs :=
  ⟨xs'.bound,xs'.absent rfl⟩

/-- Identifier bound names come from the lexical tree. For a pattern,
the names and the BindingInitialization operation come from the
destructuring compiler. -/
theorem bare_identifier
    (bound : boundNames (.production .BindingIdentifier a σ as') = .ok [name])
    (id : compile r opts cfg (0::path) (.production .BindingIdentifier a σ as') = .ok (.name name)) :
    Entries r opts cfg path varDecl
      (.production (entryNT varDecl) span ρ [.production .BindingIdentifier a σ as'])
      [([name],.identifier name none)] := by
  have valid : localCheck r opts cfg
      (.production (entryNT varDecl) span ρ [.production .BindingIdentifier a σ as']) = .ok () := by
    cases varDecl
    · rfl
    · change (show ModuleResult Unit from do
        let _ ← boundNames (.production .BindingIdentifier a σ as')
        pure ()) = _
      rw [bound]
      rfl
  refine ⟨?_,?_,?_⟩
  · rw [compile_node (by cases varDecl <;> decide) valid (children_cons id children_nil)]
    cases varDecl <;> rfl
  · cases varDecl <;> exact bound
  · rintro rfl; rfl

theorem initialized_identifier
    (bound : boundNames (.production .BindingIdentifier a σ as') = .ok [name])
    (id : compile r opts cfg (0::path) (.production .BindingIdentifier a σ as') = .ok (.name name))
    (init : compile r opts cfg (1::path) (.production .Initializer b τ bs) = .ok (.expr x)) :
    Entries r opts cfg path varDecl (.production (entryNT varDecl) span ρ
      [.production .BindingIdentifier a σ as',.production .Initializer b τ bs])
      [([name],.identifier name (some x.code))] := by
  have valid : localCheck r opts cfg (.production (entryNT varDecl) span ρ
      [.production .BindingIdentifier a σ as',.production .Initializer b τ bs]) = .ok () := by
    cases varDecl
    · rfl
    · change (show ModuleResult Unit from do
        let _ ← boundNames (.production .BindingIdentifier a σ as')
        pure ()) = _
      rw [bound]
      rfl
  refine ⟨?_,?_,?_⟩
  · rw [compile_node (by cases varDecl <;> decide) valid
      (children_cons id (children_cons init children_nil))]
    cases varDecl <;> rfl
  · cases varDecl <;> exact bound
  · rintro rfl; rfl

theorem initialized_pattern
    (bound : boundNames (.production .BindingPattern a σ as') = .ok p.names)
    (pat : compile r opts cfg (0::path) (.production .BindingPattern a σ as') =
      .ok (.pattern (.binding p)))
    (init : compile r opts cfg (1::path) (.production .Initializer b τ bs) = .ok (.expr x)) :
    Entries r opts cfg path varDecl (.production (entryNT varDecl) span ρ
      [.production .BindingPattern a σ as',.production .Initializer b τ bs])
      [(p.names,.pattern x.code p)] := by
  have valid : localCheck r opts cfg (.production (entryNT varDecl) span ρ
      [.production .BindingPattern a σ as',.production .Initializer b τ bs]) = .ok () := by
    cases varDecl
    · rfl
    · change (show ModuleResult Unit from do
        let _ ← boundNames (.production .BindingPattern a σ as')
        pure ()) = _
      rw [bound]
      rfl
  refine ⟨?_,?_,?_⟩
  · rw [compile_node (by cases varDecl <;> decide) valid
      (children_cons pat (children_cons init children_nil))]
    cases varDecl <;> rfl
  · simp only [names,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    cases varDecl <;> exact bound
  · rintro rfl; rfl

theorem Entries.single (entry : Entries r opts cfg (0::path) varDecl
    (.production (entryNT varDecl) a σ as') xs) :
    Entries r opts cfg path varDecl (.production (listNT varDecl) span ρ
      [.production (entryNT varDecl) a σ as']) xs := by
  refine ⟨?_,?_,?_⟩
  · rw [compile_node (by cases varDecl <;> decide) (by cases varDecl <;> rfl)
      (children_cons entry.compiled children_nil)]
    cases varDecl <;> rfl
  · cases varDecl <;> exact entry.bound
  · rintro rfl
    change (StatementErrors.missingInitializer (.production (entryNT false) a σ as') || false) = _
    rw [Bool.or_false,entry.absent rfl]

theorem Entries.append
    (prev : Entries r opts cfg (0::path) varDecl (.production (listNT varDecl) a σ as') xs)
    (last : Entries r opts cfg (2::path) varDecl (.production (entryNT varDecl) b τ bs) ys) :
    Entries r opts cfg path varDecl (.production (listNT varDecl) span ρ
      [.production (listNT varDecl) a σ as',.terminal comma,.production (entryNT varDecl) b τ bs])
      (xs ++ ys) := by
  refine ⟨?_,?_,?_⟩
  · rw [compile_node (by cases varDecl <;> decide) (by cases varDecl <;> rfl)
      (children_cons prev.compiled (children_cons terminal (children_cons last.compiled children_nil)))]
    cases varDecl <;> rfl
  · have joined : (show ModuleResult (List JSString) from do
        return (← boundNames (.production (listNT varDecl) a σ as')) ++
          (← boundNames (.production (entryNT varDecl) b τ bs))) = .ok (names (xs ++ ys)) := by
      rw [prev.bound,last.bound]
      simp only [names,List.flatMap_append]; rfl
    cases varDecl <;> exact joined
  · rintro rfl
    change (StatementErrors.missingInitializer (.production (listNT false) a σ as') ||
        (false || (StatementErrors.missingInitializer (.production (entryNT false) b τ bs) || false))) =
      missing (xs ++ ys)
    rw [prev.absent rfl,last.absent rfl,Bool.or_false,Bool.false_or]
    simp only [missing,List.any_append]

end Ecma262.Runtime.DeclarationAudit
