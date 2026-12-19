module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.StatementAudit.BindingPatterns.Identifier
public import Ecma262.Runtime.StatementAudit.Targets
public import Ecma262.Runtime.StatementAudit.Conditional.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total.Hoist
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained)
open FunctionLists
open Nested (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y : Node} {ctx : Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys zs : List Node}

/-- The grammar flags of direct calls survive both supplemental parses
below this node and restoration of original ASI spans. -/
theorem layout (p : Retained c k (.production k ts ρ xs)) (syn : LexicalAudit.syntactic k)
    (stable : k ∉ replaced) : StatementAudit.Layout c k ρ xs := by
  generalize eq : Node.production k ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    obtain ⟨r,mem,f⟩ := Layouts.layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      obtain ⟨tags,calls⟩ := StatementAudit.preserve_children f (StatementAudit.unchanged _) mask
      exact ⟨⟨r,mem,tags⟩,calls⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      obtain ⟨tags,calls⟩ := StatementAudit.preserve_children f below mask
      exact ⟨⟨r,mem,tags⟩,calls⟩
    | assignment _ _ context =>
      unfold Supplemental.assignmentContext at context
      have alt := (Bool.and_eq_true_iff.mp context).2
      split at alt <;> first | contradiction | exact False.elim (stable (by decide))
    | _ => exact False.elim (stable (by decide))

/-- StringValue is checked even for an identifier outside any enclosing
scope's bound-name list. In particular the actual lexical derivation and
the ASI restoration suffice, without a separate length hypothesis. -/
theorem binding (site : Site ctx (.production .BindingIdentifier ts ρ xs)) :
    ∃ name, boundNames (.production .BindingIdentifier ts ρ xs) = .ok [name] ∧
      identifierStringValue (.production .BindingIdentifier ts ρ xs) = some name := by
  obtain ⟨_,raw⟩ := generated site
  obtain ⟨_,_,_,_,ok,loc,_,_⟩ := site
  obtain ⟨_,_,primary⟩ := StatementAudit.primary_at ok loc
  obtain ⟨_,_,read⟩ := bindingChecks primary
  obtain ⟨_,names⟩ := (StatementAudit.BindingPatterns.spelling_of_retained raw).bound read
  obtain ⟨_,_,parsed⟩ := ok.syntaxTree
  obtain ⟨name,rfl,dec⟩ := StatementAudit.Hoistable.id_same parsed loc rfl names
  exact ⟨name,names,dec⟩

theorem named (p : Retained c k (.production k ts ρ xs))
    (kind : k ∈ StatementAudit.Hoistable.kinds) (off : ρ .Default = false) :
    ∃ d : StatementAudit.Hoistable.Form, Node.production k ts ρ xs = d.node ∧ d.Good := by
  generalize he : Node.production k ts ρ xs = z at p
  cases p with
  | @make σ u rest ys refined lic step mask =>
    have same : ρ = σ := by cases step <;> cases he <;> rfl
    cases same
    rw [← he]
    exact StatementAudit.Hoistable.from_refinement lic step he off kind

theorem names {d : StatementAudit.Hoistable.Form} (site : Site ctx d.node) :
    ∃ name, boundNames d.node = .ok [name] ∧ identifierStringValue d.name = some name := by
  rw [d.bound]
  have mem : d.name ∈ d.node.children := by
    simp [StatementAudit.Hoistable.Form.node,Node.children,StatementAudit.Hoistable.Form.args]
  exact binding (site.down (child mem).position)

/-- Ordinary, generator, async and async-generator declarations have
the same binding and body obligations, including their own jump checks. -/
theorem header (site : Site ctx (.production k ts ρ xs)) (kind : k ∈ StatementAudit.Hoistable.kinds)
    (off : ρ .Default = false) : Nested.header (.production k ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨d,eq,_⟩ := named p kind off
  have src : Site ctx d.node := eq ▸ site
  obtain ⟨name,bound,_⟩ := names src
  have yes : body Nested.itemTag d.body = true :=
    headerBody (src.down (child (FunctionBody.Declaration.member d)).position)
      (FunctionBody.Declaration.body_kind d)
  simp only [Nested.header,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true']
  refine ⟨⟨⟨kind,off⟩,?_⟩,?_⟩
  · rw [eq,bound]; rfl
  · have last : xs.reverse[1]? = some d.body := by
      change Node.production k ts ρ xs = .production d.kind d.span d.env d.args at eq
      cases eq
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl
    rw [last]; exact yes

private theorem tagRow (l : StatementAudit.Layout c j ρ xs)
    (member : Node.production k us σ ys ∈ xs) :
    ∃ row ∈ rows c j, Tag.call k σ ∈ row.map (symbol c ρ) := by
  obtain ⟨row,m,eq⟩ := l.row
  exact ⟨row,m,eq ▸ List.mem_map_of_mem (f := tag) member⟩

theorem declarationOff (site : Site ctx (.production .Declaration ts ρ xs))
    (member : Node.production .HoistableDeclaration us σ ys ∈ xs) : σ .Default = false := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := tagRow (layout p rfl (by decide)) member
  change a ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases List.mem_singleton.mp h <;> rfl

theorem hoistOff (site : Site ctx (.production .HoistableDeclaration ts ρ xs))
    (member : Node.production k us σ ys ∈ xs) :
    k ∈ StatementAudit.Hoistable.kinds ∧ σ .Default = ρ .Default := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := tagRow (layout p rfl (by decide)) member
  change a ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases List.mem_singleton.mp h <;> exact ⟨by decide,rfl⟩

private theorem ifOff (shape : StatementAudit.Conditional.Form xs)
    (member : Node.production .FunctionDeclaration us σ ys ∈ xs) : σ .Default = false := by
  cases shape with
  | one a =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h <;> cases h
    cases a; assumption
  | two a b =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h <;> cases h
    · cases a; assumption
    · cases b; assumption

/-- Annex B conditionals and direct labelled functions must be named.
Unlike script-only origin proofs this does not assume Return is disabled
on the enclosing statement. -/
theorem directOff (site : Site ctx (.production j ts ρ xs))
    (parentTag : j = .IfStatement ∨ j = .LabelledItem)
    (member : Node.production .FunctionDeclaration us σ ys ∈ xs) : σ .Default = false := by
  obtain ⟨_,p⟩ := generated site
  rcases parentTag with rfl|rfl
  · exact ifOff (StatementAudit.Conditional.form (layout p rfl (by decide))) member
  · obtain ⟨a,m,h⟩ := tagRow (layout p rfl (by decide)) member
    change a ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> cases List.mem_singleton.mp h <;> rfl

theorem directHeader (site : Site ctx (.production j ts ρ xs))
    (parentTag : j = .IfStatement ∨ j = .LabelledItem)
    (member : Node.production .FunctionDeclaration us σ ys ∈ xs) :
    Nested.header (.production .FunctionDeclaration us σ ys) = true :=
  header (site.down (child member).position) (by decide) (directOff site parentTag member)


theorem wrapped (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ [.production .HoistableDeclaration vs τ
      [.production k ws υ ys]]])) :
    k ∈ StatementAudit.Hoistable.kinds ∧ υ .Default = false := by
  have decl := site.down ⟨[0],rfl⟩
  have hoist := site.down ⟨[0,0],rfl⟩
  obtain ⟨kind,same⟩ := hoistOff hoist (.head _)
  exact ⟨kind,same.trans (declarationOff decl (.head _))⟩

/-- Extract the concrete declaration child from the restored grammar,
including the default argument supplied by the enclosing Declaration. -/
theorem declaration (site : Site ctx (.production .StatementListItem ts ρ
    [.production .Declaration us σ [.production .HoistableDeclaration vs τ xs]])) :
    Nested.declaration (.production .StatementListItem ts ρ
      [.production .Declaration us σ [.production .HoistableDeclaration vs τ xs]]) = true := by
  obtain ⟨_,p⟩ := generated (site.down ⟨[0,0],rfl⟩)
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases h with
    | call _ tail =>
      cases tail
      exact header (site.down ⟨[0,0,0],rfl⟩) (wrapped site).1 (wrapped site).2

end Ecma262.Runtime.ExpressionCoverage.Total.Hoist
