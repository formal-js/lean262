module

public import Ecma262.Runtime.ImportAudit.Purity
public import Ecma262.Runtime.ImportAudit.Validation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar Declarations
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A module with ordinary statements and exports interspersed.
Import records are indexed separately from the other module items. -/
inductive Row : Branch → List Raw → Prop where
  | declaration (shape : Declaration b raw) (plain : Plain (b.node .ImportDeclaration)) :
    Row ⟨ts,ρ,[b.node .ImportDeclaration]⟩ [raw]
  | exported (b : Branch) : Row ⟨ts,ρ,[b.node .ExportDeclaration]⟩ []
  | statement (b : Branch) : Row ⟨ts,ρ,[b.node .StatementListItem]⟩ []

inductive Rows : Branch → List Raw → Prop where
  | first (item : Row b xs) : Rows ⟨ts,ρ,[b.node .ModuleItem]⟩ xs
  | more (prior : Rows prev xs) (item : Row b ys) :
    Rows ⟨ts,ρ,[prev.node .ModuleItemList,b.node .ModuleItem]⟩ (xs ++ ys)

inductive Module : Node → List Raw → Prop where
  | empty : Module (.production .Module ts ρ []) []
  | body (items : Rows b xs) : Module (.production .Module ts ρ
      [.production .ModuleBody us σ [b.node .ModuleItemList]]) xs

private theorem row (rule : r ∈ productions cfg .ModuleItem)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ xs, Row ⟨span,ρ,d.forest⟩ xs := by
  change r ∈ rulesModuleItem at rule
  simp only [rulesModuleItem,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl
  · cases d with
    | call sub _ child _ next =>
      cases next
      obtain ⟨_,shape⟩ := generatedDeclaration sub child _
      exact ⟨_,.declaration shape (pureDeclaration sub child _)⟩
  · cases d with
    | call _ _ _ _ next =>
      cases next
      exact ⟨_,.exported ⟨_,_,_⟩⟩
  · cases d with
    | call _ _ _ _ next =>
      cases next
      exact ⟨_,.statement ⟨_,_,_⟩⟩

private theorem rows (rule : r ∈ productions cfg .ModuleItemList)
    (d : Derivation cfg (productions cfg) ρ atoms src rest)
    (eq : atoms = r.rhs) (span : Stream) :
    ∃ xs, Rows ⟨span,ρ,d.forest⟩ xs := by
  change r ∈ rulesModuleItemList at rule
  induction d generalizing r span
  all_goals simp only [rulesModuleItemList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case call sub _ body _ next ih _ =>
    rcases rule with rfl | rfl <;> cases eq
    · cases next
      obtain ⟨_,item⟩ := row sub body _
      exact ⟨_,.first item⟩
    · obtain ⟨_,prior⟩ := ih rfl _ sub
      cases next with
      | call last _ node _ done =>
        cases done
        obtain ⟨_,item⟩ := row last node _
        exact ⟨_,.more prior item⟩
  all_goals rcases rule with rfl | rfl <;> cases eq

private theorem moduleBody (rule : r ∈ productions cfg .ModuleBody)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span ts : Stream) (env : Env) :
    ∃ xs, Module (.production .Module ts env [.production .ModuleBody span ρ d.forest]) xs := by
  change r ∈ rulesModuleBody at rule
  cases List.mem_singleton.mp rule
  cases d with
  | call sub _ body _ next =>
    cases next
    obtain ⟨_,items⟩ := rows sub body rfl _
    exact ⟨_,.body items⟩

private theorem generatedRoot (rule : r ∈ productions cfg .Module)
    (body : Derivation cfg (productions cfg) ρ r.rhs src rest) (ts : Stream) :
    ∃ xs, Module (.production .Module ts ρ body.forest) xs := by
  change _ ∈ rulesModule at rule
  cases List.mem_singleton.mp rule
  cases body with
  | skip done =>
    cases done
    exact ⟨_,.empty⟩
  | take more =>
    cases more with
    | call sub _ parts _ done =>
      cases done
      exact moduleBody sub parts _ _ _

theorem generated (d : Parse cfg .Module [] tokens) : ∃ xs, Module (root d) xs := by
  cases d with
  | call rule _ body _ next =>
    cases next
    exact generatedRoot rule body _

def records (rows : List Raw) : ModuleResult (List ImportEntry) := do
  return (← rows.mapM check).flatMap ModuleSyntax.imports

private theorem no_imports {tree : Node} (ok : exportDeclarationSyntax tree = .ok m) :
    m.imports = [] := by
  unfold exportDeclarationSyntax at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | cases ok; rfl

structure ConsistentRow (n : Node) (xs : List Raw) : Prop where
  entries : ∀ m, moduleSyntax n = .ok m → records xs = .ok m.imports
  lexical : ∀ m ns, moduleSyntax n = .ok m → lexicallyDeclaredNames n = .ok ns →
    (importedLocalNames m.imports).Sublist ns

theorem request_ok (ok : request src ys = .ok q) : Canonical q := by
  simp only [request,Bind.bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | cases ok; exact canonical _ (by assumption)

theorem Declaration.valid (d : Declaration b raw)
    (ok : moduleSyntax (b.node .ImportDeclaration) = .ok m) :
    ∃ q, m = {requests := [q], imports := m.imports} ∧ Canonical q ∧
      raw.specs.mapM (entry q) = .ok m.imports ∧ (importedLocalNames m.imports).Nodup := by
  rw [d.syntax] at ok
  unfold check at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,rfl,request_ok (by assumption),by assumption,by assumption⟩

theorem Row.consistent (item : Row b xs) : ConsistentRow (b.node .ModuleItem) xs := by
  cases item with
  | @declaration b raw _ _ d _ =>
    have eq : ∀ m, moduleSyntax (b.node .ImportDeclaration) = .ok m →
        records [raw] = .ok m.imports := by
      intro m ok
      rw [d.syntax] at ok
      simp only [records,List.mapM_cons,List.mapM_nil,ok,Bind.bind,pure,Except.bind,Except.pure]
      simp
    refine ⟨eq,?_⟩
    intro m ns ok lex
    obtain ⟨_,_,_,read,_⟩ := d.valid ok
    change (do return (← [b.node .ImportDeclaration].mapM boundNames).flatten :
      ModuleResult (List JSString)) = .ok ns at lex
    simp only [List.mapM_cons,List.mapM_nil,d.names read,Bind.bind,pure,Except.bind,Except.pure] at lex
    simp at lex
    rw [lex]; exact .refl _
  | exported b =>
    have empty : ∀ m, exportDeclarationSyntax (b.node .ExportDeclaration) = .ok m →
        m.imports = [] := fun _ ok => no_imports ok
    constructor
    · intro m ok; rw [empty _ ok]; rfl
    · intro m ns ok _; rw [empty _ ok]; exact List.nil_sublist _
  | statement =>
    constructor
    · intro m ok; cases ok; rfl
    · intro m ns ok _; cases ok; exact List.nil_sublist _

end Ecma262.Runtime.ImportAudit
