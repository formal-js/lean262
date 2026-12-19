module

public import Ecma262.Runtime.DeclarationAudit.Identifier
public import Ecma262.Runtime.DeclarationAudit.Effects
public import Ecma262.Runtime.DeclarationAudit.Forms

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar ScriptSyntax ReferenceRecords

/-- The using alternatives have another production between the lexical
declaration and the list, which contributes to the compiler's AST path. -/
def tree (k : Declarations.Kind) (span : Stream) (ρ nested : Env)
    (head list : Node) (semi : Stream) : Node :=
  if disposing k then
    .production .LexicalDeclaration span ρ [inner k span nested head list semi]
  else inner k span ρ head list semi

def listPath (k : Declarations.Kind) (path : List Nat) :=
  1 :: (if disposing k then 0 :: path else path)

variable {k : Declarations.Kind} {span ts semi first : Stream} {ρ env nested : Env}
  {head : Node} {children : List Node} {xs : BindingList}
  {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}

theorem local_guard (shape : Head k head)
    (attrs : Attributes (.production .BindingList ts env children) xs) :
    localCheck r opts cfg (tree k span ρ nested head (.production .BindingList ts env children) semi) =
      if accepted k xs then .ok () else .error .syntaxError := by
  cases k
  case mutable | constant => exact check_lexical (span := span) (ρ := ρ) (semi := semi) shape attrs
  case resource | asyncResource =>
    exact check_lexical (span := span) (ρ := nested) (semi := semi) shape attrs

theorem lexical_names (shape : Head k head)
    (attrs : Attributes (.production .BindingList ts env children) xs) :
    let decl := tree k span ρ nested head (.production .BindingList ts env children) semi
    boundNames decl = .ok (names xs) ∧
    isConstantDeclaration decl = .ok (constant k) ∧
    isUsingDeclaration decl = .ok (k == .resource) ∧
    isAwaitUsingDeclaration decl = .ok (k == .asyncResource) := by
  have facts := static_kind (span := span) (ρ := if disposing k then nested else ρ)
    (semi := semi) (ts := ts) (env := env) (children := children) shape
  obtain ⟨const,usingDecl,asyncDecl,namesEq⟩ := facts
  cases k <;> exact ⟨namesEq.trans attrs.bound,const,usingDecl,asyncDecl⟩

private theorem translate_inner
    (shape : Head k head)
    (entries : Entries r opts cfg (1::path) false (.production .BindingList ts env children) xs)
    (valid : accepted k xs = true) :
    compile r opts cfg path (inner k span ρ head (.production .BindingList ts env children) semi) =
      .ok (.body (lexicalBody cfg.strict k xs)) := by
  have ok : localCheck r opts cfg
      (inner k span ρ head (.production .BindingList ts env children) semi) = .ok () := by
    have ok := check_lexical (span := span) (ρ := ρ) (semi := semi) shape entries.attributes
    rw [valid] at ok
    cases k <;> first | exact ok | rfl
  unfold inner at ok ⊢
  rw [compile_node (by cases k <;> decide) ok
    (children_cons (compile_head shape) (children_cons entries.compiled (children_cons terminal children_nil)))]
  have compiler := lexical_translation (k := k) (xs := xs) cfg.strict
  rw [valid] at compiler
  cases k <;> exact compiler

/-- Both source and compiled binding-list checks reject exactly the
three declaration-local early errors, once the head has been refined
and the constituent bindings have translated. -/
theorem compile_lexical
    (shape : Head k head)
    (entries : Entries r opts cfg (listPath k path) false (.production .BindingList ts env children) xs) :
    compile r opts cfg path (tree k span ρ nested head (.production .BindingList ts env children) semi) =
      if accepted k xs then .ok (.body (lexicalBody cfg.strict k xs)) else .error .syntaxError := by
  have guard := local_guard (r := r) (opts := opts) (cfg := cfg) (span := span)
    (ρ := ρ) (nested := nested) (semi := semi) shape entries.attributes
  cases valid : accepted k xs <;> rw [valid] at guard
  case false =>
    cases k <;> unfold tree at guard ⊢ <;> simp only [disposing,ite_true,Bool.false_eq_true,ite_false,
      inner] at guard ⊢ <;> exact reject_node (by decide) guard
  case true =>
    simp only [ite_true] at guard ⊢
    have ok := translate_inner (span := span) (ρ := if disposing k then nested else ρ)
      (semi := semi) (path := if disposing k then 0::path else path) shape entries valid
    cases k
    case mutable | constant => exact ok
    case resource | asyncResource =>
      simp only [tree,disposing,ite_true] at guard ⊢
      rw [compile_node (by decide) guard (children_cons ok children_nil)]
      rfl

/-- No duplicate-name or initializer guard for var. Each declaration
contributes a separate VarScoped binding group in source order. -/
theorem compile_var (word : spelling first = varWord)
    (entries : Entries r opts cfg (1::path) true (.production .VariableDeclarationList ts env children) xs) :
    let decl := Node.production .VariableStatement span ρ
      [.terminal first,.production .VariableDeclarationList ts env children,.terminal semi]
    boundNames decl = .ok (names xs) ∧
      compile r opts cfg path decl = .ok (.body (variables cfg.strict xs)) := by
  refine ⟨entries.bound,?_⟩
  rw [compile_node (by decide) rfl
    (children_cons terminal (children_cons entries.compiled (children_cons terminal children_nil))),word]
  rfl

/-- Complete translation-to-effect bridge. The lexical metadata is
used by declaration instantiation. A direct using declaration also
marks its containing statement list for scope-exit disposal. -/
theorem lexical_evaluation
    (shape : Head k head)
    (entries : Entries r opts cfg (listPath k path) false (.production .BindingList ts env children) xs)
    (valid : accepted k xs = true) :
    ∃ body : ScriptBody,
      compile r opts cfg path (tree k span ρ nested head (.production .BindingList ts env children) semi) =
        .ok (.body body) ∧
      body.lexical = (names xs).map (fun n => ⟨n,constant k⟩) ∧
      blockDecls body = [.lexical (names xs) (constant k)] ∧
      body.usingDecl = disposing k ∧
      ∀ δ h final out, Runs δ h (body.run r) final out ↔
        steps (lexical δ r cfg.strict (mode r k)) (.normal none)
          ((bindingItems xs).map (·.denote r)) h final out := by
  refine ⟨lexicalBody cfg.strict k xs,?_,rfl,rfl,rfl,?_⟩
  · rw [compile_lexical shape entries,valid]; rfl
  · intro δ h final out
    change run δ (lexicalDeclaration r cfg.strict (IR.Dispose.denoteOpt r (disposal k))
      (IR.Binding.denoteAll r (bindingItems xs))) h final _ ↔ _
    rw [disposal_denote,IR.Binding.denoteAll_eq,lexical_statement]

theorem variable_evaluation (word : spelling first = varWord)
    (entries : Entries r opts cfg (1::path) true (.production .VariableDeclarationList ts env children) xs) :
    ∃ body : ScriptBody,
      compile r opts cfg path (.production .VariableStatement span ρ
        [.terminal first,.production .VariableDeclarationList ts env children,.terminal semi]) =
        .ok (.body body) ∧
      body.variables.flatMap IR.VarDecl.names = names xs ∧
      body.lexical = [] ∧
      ∀ δ h final out, Runs δ h (body.run r) final out ↔
        steps (variableAction δ r cfg.strict) (.normal none)
          ((bindingItems xs).map (·.denote r)) h final out := by
  refine ⟨variables cfg.strict xs,(compile_var word entries).2,?_,rfl,?_⟩
  · simp only [variables,List.flatMap_map,IR.VarDecl.names,names]
  · intro δ h final out
    change run δ (variableStatement r cfg.strict (IR.Binding.denoteAll r (bindingItems xs))) h final _ ↔ _
    rw [IR.Binding.denoteAll_eq,variable_statement]

end Ecma262.Runtime.DeclarationAudit
