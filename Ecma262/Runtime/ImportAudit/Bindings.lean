module

public import Ecma262.Runtime.ImportAudit.Attributes
public import Ecma262.Grammar.Declarations.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ModuleNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- A subtree indexed by its production tag. -/
structure Branch where
  span : Stream
  env : Env
  children : List Node

def Branch.node (x : Branch) (tag : NT) := Node.production tag x.span x.env x.children

def Consistent (b : Branch) : Prop :=
  ∀ s, importedBinding (b.node .ImportedBinding) = .ok s →
    boundNames (b.node .ImportedBinding) = .ok [s]

private theorem points (a b : Stream) (ρ σ : Env) (token : Node) :
    identifierCodePoints (.production .BindingIdentifier a ρ
      [.production .Identifier b σ [token]]) = identifierCodePoints token := by
  let combine (p : Option Source) : Option Source := do return (← [p].mapM id).flatten
  have eq (p) : combine p = p := by cases p <;> simp [combine]
  exact (eq (combine (identifierCodePoints token))).trans (eq _)

private theorem proper (t : Token) (a b c span : Stream) (ρ σ τ env : Env)
    (first : Node) (more : List Node) :
    Consistent ⟨span,env,[.production .BindingIdentifier a ρ
      [.production .Identifier b σ [.token .IdentifierName t
        [.production .IdentifierName c τ (first :: more)]]]]⟩ := by
  let tok := Node.token .IdentifierName t [.production .IdentifierName c τ (first :: more)]
  let node := Node.production .BindingIdentifier a ρ [.production .Identifier b σ [tok]]
  intro s ok
  change binding node = .ok s at ok
  change (do return [← identifier tok] : ModuleResult (List JSString)) = .ok [s]
  simp only [node,binding,identifierStringValue,points] at ok
  simp only [tok,identifier] at *
  split at ok <;> try contradiction
  rename_i permitted
  cases ps : identifierCodePoints (.token .IdentifierName t
      [.production .IdentifierName c τ (first :: more)]) with
  | none => simp [ps] at ok
  | some seq =>
    cases seq with
    | nil => simp [ps] at ok; contradiction
    | cons p seq =>
      simp only [ps] at ok
      cases eq : fromUnits ((p :: seq).flatMap UTF16.encode) <;>
        simp only [bind,pure,Option.bind,eq,Except.bind,Except.pure] at ok ⊢
      all_goals
        repeat' split at ok
        all_goals first | contradiction | cases ok; rfl

private theorem nonempty (rule : r ∈ productions cfg .IdentifierName)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) :
    ∃ x xs, d.forest = x :: xs := by
  change r ∈ rulesIdentifierName at rule
  simp [rulesIdentifierName] at rule
  rcases rule with rfl|rfl <;> cases d <;> exact ⟨_,_,rfl⟩

private theorem name (d : Derivation cfg (productions cfg) ρ [.call .IdentifierName []] src rest) :
    ∃ a env x xs, d.forest = [.production .IdentifierName a env (x::xs)] := by
  cases d with
  | call rule _ sub _ next =>
    cases next
    obtain ⟨_,_,eq⟩ := nonempty rule sub
    simp only [Derivation.forest,eq]
    exact ⟨_,_,_,_,rfl⟩

private theorem identifierTree (rule : r ∈ productions cfg .Identifier)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) :
    ∃ t a env x xs, d.forest = [.token .IdentifierName t
      [.production .IdentifierName a env (x::xs)]] := by
  change r ∈ rulesIdentifier at rule
  cases List.mem_singleton.mp rule
  cases d with
  | token lex next =>
    cases next
    obtain ⟨_,_,_,_,eq⟩ := name lex
    simp only [Derivation.forest,eq]
    exact ⟨_,_,_,_,_,rfl⟩

inductive BindingSyntax : Branch → Prop where
  | name : BindingSyntax ⟨span,env,[.production .BindingIdentifier a ρ
      [.production .Identifier b σ [.token .IdentifierName t
        [.production .IdentifierName c τ (first :: more)]]]]⟩
  | reserved (bad : validIdentifier true true
        (.production .BindingIdentifier [token] ρ [.terminal [token]]) = false)
      (spanOk : a = [token] ∨ a = []) :
    BindingSyntax ⟨span,env,[.production .BindingIdentifier a ρ [.terminal [token]]]⟩

theorem BindingSyntax.consistent (ok : BindingSyntax b) : Consistent b := by
  cases ok with
  | name => exact proper _ _ _ _ _ _ _ _ _ _ _
  | reserved bad span =>
    intro s result
    rcases span with rfl|rfl
    · simp only [Branch.node,importedBinding,binding,bad] at result
      contradiction
    · contradiction

private theorem bindingTree (rule : r ∈ productions cfg .BindingIdentifier)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (a span : Stream) (env : Env)
    (matched : src = a ++ rest) :
    BindingSyntax ⟨span,env,[.production .BindingIdentifier a ρ d.forest]⟩ := by
  change r ∈ rulesBindingIdentifier at rule
  simp [rulesBindingIdentifier] at rule
  rcases rule with rfl|rfl|rfl
  · cases d with
    | call ruleId _ child _ next =>
      cases next
      obtain ⟨_,_,_,_,_,eq⟩ := identifierTree ruleId child
      simp only [Derivation.forest,eq]
      exact .name
  all_goals
    cases d with
    | word wordEq next =>
      cases next
      rename_i token
      have same : a = [token] := List.append_cancel_right matched.symm
      subst a
      have no : validIdentifier true true
          (.production .BindingIdentifier [token] ρ [.terminal [token]]) = false := by
        simp only [validIdentifier,identifierCodePoints,Node.fold,Node.text,Node.span,spelling,
          List.flatMap_cons,List.flatMap_nil,List.append_nil,wordEq,Bool.or_true,Bool.and_true]
        rfl
      exact .reserved no (.inl rfl)

theorem binding_ok (rule : r ∈ productions cfg .ImportedBinding)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    BindingSyntax ⟨span,ρ,d.forest⟩ := by
  change r ∈ rulesImportedBinding at rule
  cases List.mem_singleton.mp rule
  cases d with
  | call ruleId _ child _ next =>
    cases next
    exact bindingTree ruleId child _ span _ rfl

end Ecma262.Runtime.ImportAudit
