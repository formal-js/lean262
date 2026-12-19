module

public import Ecma262.Runtime.SourceDecision
public import Ecma262.Runtime.SourceTranslation
public import Ecma262.Runtime.SourceAgreement.Blocks.Source

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI SourceCode Conformance
open SourceTranslation SourceAgreement SourceAgreement.Blocks SourceAgreement.Blocks.Sequence

variable {n x : Node} {s : Shape} {ss : List Shape} {xs : List Node}
    {nt : NT} {a m : Bool} {args : List Param} {src : Source} {p : Profile}

private theorem prod (eq : shape n = .production nt args ss) :
    ∃ ts e xs, n = .production nt ts e xs ∧ xs.map shape = ss := by
  cases n with
  | terminal | token => simp [shape_terminal,shape_token] at eq
  | production k ts e xs =>
    rw [shape_production] at eq
    cases eq
    exact ⟨_,_,_,rfl,rfl⟩

private theorem term (eq : shape n = .terminal 1) :
    ∃ ts, n = .terminal ts := by
  cases n with
  | terminal => exact ⟨_,rfl⟩
  | token | production => simp [shape_token,shape_production] at eq

private theorem single (eq : xs.map shape = [s]) :
    ∃ x, xs = [x] ∧ shape x = s := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp at eq
    exact ⟨x,by rw [eq.2],eq.1⟩

private theorem last (eq : xs.map shape = ss ++ [s]) :
    ∃ ys x, xs = ys ++ [x] ∧ ys.map shape = ss ∧ shape x = s := by
  obtain ⟨ys,zs,rfl,left,right⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨x,rfl,tail⟩ := single right
  exact ⟨ys,x,rfl,left,tail⟩

private theorem wrap (eq : shape n = .production nt args [s]) :
    ∃ ts e x, n = .production nt ts e [x] ∧ shape x = s := by
  obtain ⟨ts,e,_,rfl,children⟩ := prod eq
  obtain ⟨x,rfl,h⟩ := single children
  exact ⟨ts,e,x,rfl,h⟩

private theorem semi (eq : shape n = item false a empty) : BlockItem n := by
  obtain ⟨_,_,_,rfl,st⟩ := wrap eq
  obtain ⟨_,_,_,rfl,empty⟩ := wrap st
  obtain ⟨_,_,_,rfl,mark⟩ := wrap empty
  obtain ⟨_,rfl⟩ := term mark
  exact .empty

private theorem nested (inside : ∀ {ys : List Node}, ys.map shape = ss → BlockList ys)
    (eq : shape n = item false a (group a ss)) : BlockItem n := by
  obtain ⟨_,_,_,rfl,st⟩ := wrap eq
  obtain ⟨_,_,_,rfl,stmt⟩ := wrap st
  obtain ⟨_,_,_,rfl,block⟩ := wrap stmt
  obtain ⟨_,_,_,rfl,children⟩ := prod block
  obtain ⟨ys,_,rfl,first,close⟩ := last children
  obtain ⟨_,rfl⟩ := term close
  cases ys with
  | nil => contradiction
  | cons h tail =>
    obtain ⟨op,others⟩ := List.cons.inj first
    obtain ⟨_,rfl⟩ := term op
    exact .block (inside others)

private theorem asItem (ok : BlockItem x) : Item x := by
  cases ok with
  | block body => exact .block body
  | empty => exact .empty

inductive ModuleBlocks : Node → Prop where
  | first {x : Node} (stmt : BlockItem x) : ModuleBlocks
      (.production .ModuleItemList ts ρ [.production .ModuleItem us σ [x]])
  | more {prior x : Node} (prev : ModuleBlocks prior) (stmt : BlockItem x) : ModuleBlocks
      (.production .ModuleItemList ts ρ [prior,.production .ModuleItem us σ [x]])

theorem ModuleBlocks.items (form : ModuleBlocks n) : ModuleItems n := by
  induction form with
  | first stmt => exact .first (asItem stmt)
  | more _ stmt ih => exact .more ih (asItem stmt)

inductive ScriptBlocks : Node → Prop where
  | empty : ScriptBlocks (.production .Script ts ρ [])
  | body {x : Node} (stmts : BlockList [x]) :
      ScriptBlocks (.production .Script ts ρ [.production .ScriptBody us σ [x]])

inductive ModuleForm : Node → Prop where
  | empty : ModuleForm (.production .Module ts ρ [])
  | body {x : Node} (stmts : ModuleBlocks x) :
      ModuleForm (.production .Module ts ρ [.production .ModuleBody us σ [x]])

private inductive Fits : Bool → List Node → Prop where
  | block {xs : List Node} (body : BlockList xs) : Fits false xs
  | empty : Fits true []
  | modules {x : Node} (items : ModuleBlocks x) : Fits true [x]

private theorem Fits.inside (ok : Fits false xs) : BlockList xs := by
  cases ok with | block body => exact body

private theorem Fits.add (prev : ∀ {ys : List Node}, ys.map shape = ss → Fits m ys)
    (ok : ∀ {y}, shape y = item false a s → BlockItem y)
    (eq : xs.map shape = Sequence.append m a ss s) : Fits m xs := by
  obtain ⟨_,rfl,node⟩ := single eq
  cases m with
  | false =>
    obtain ⟨_,_,_,rfl,children⟩ := prod node
    obtain ⟨_,_,rfl,rest,tail⟩ := last children
    exact .block (.snoc (prev rest).inside (ok tail))
  | true =>
    obtain ⟨_,_,_,rfl,children⟩ := prod node
    obtain ⟨_,_,rfl,rest,tail⟩ := last children
    obtain ⟨_,_,_,rfl,h⟩ := wrap tail
    have current := ok h
    cases prev rest with
    | empty => exact .modules (.first current)
    | modules earlier => exact .modules (.more earlier current)

private theorem fits (seq : Sequence) (eq : xs.map shape = render m a seq) : Fits m xs := by
  induction seq generalizing xs m with
  | nil =>
    have empty : xs = [] := List.map_eq_nil_iff.mp eq
    subst xs
    cases m
    · exact .block .nil
    · exact .empty
  | semi _ prev => exact Fits.add (fun h => prev h) semi eq
  | block _ _ prev body =>
    exact Fits.add (fun h => prev h) (nested fun h => (body h).inside) eq

theorem toItems (ok : BlockList [n]) : Items n := by
  have list {ys} (good : BlockList ys) : ys = [] ∨ ∃ x, ys = [x] ∧ Items x := by
    induction good using BlockList.rec (motive_2 := fun x _ => Item x) with
    | nil => exact .inl rfl
    | snoc _ _ prev tail =>
      rcases prev with rfl|⟨xs,rfl,earlier⟩
      · exact .inr ⟨_,rfl,.first tail⟩
      · exact .inr ⟨_,rfl,.more earlier tail⟩
    | empty => exact .empty
    | block body _ => exact .block body
  rcases list ok with bad|⟨_,eq,items⟩
  · contradiction
  cases eq
  exact items

theorem source_form (entry : Entry) (parse : Text (entry.config f) entry.goal [] src n)
    (punct : punctuation n.span) : ∃ w, Top w (shape n) (entry.goal == .Module) := by
  have kind : entry.goal = .Script ∨ entry.goal = .Module := by
    cases entry <;> first | exact .inl rfl | exact .inr rfl
  cases parse with
  | parsed _ d steps refinement =>
    rw [restored_root d steps refinement] at punct
    have ok := augmented steps punct
    rw [shape_restored,← unchanged d ok kind refinement]
    exact ⟨_,top d ok kind⟩

theorem scriptForm (parse : Text (Entry.script.config f) .Script [] src n)
    (punct : punctuation n.span) : ScriptBlocks n := by
  obtain ⟨_,seq,_,eq⟩ := source_form .script parse punct
  obtain ⟨_,_,_,rfl,children⟩ := prod eq
  by_cases h : seq = .nil
  · subst seq
    cases List.map_eq_nil_iff.mp children
    exact .empty
  rw [contents_eq h] at children
  obtain ⟨_,rfl,body⟩ := single children
  obtain ⟨_,_,_,rfl,inside⟩ := prod body
  have ok : Fits false _ := fits seq inside
  cases ok.inside with
  | nil => exact False.elim (nonempty h inside.symm)
  | snoc prev last => exact .body (.snoc prev last)

theorem moduleForm (parse : Text (Entry.module.config f) .Module [] src n)
    (punct : punctuation n.span) : ModuleForm n := by
  obtain ⟨_,seq,_,eq⟩ := source_form .module parse punct
  obtain ⟨_,_,_,rfl,children⟩ := prod eq
  by_cases h : seq = .nil
  · subst seq
    cases List.map_eq_nil_iff.mp children
    exact .empty
  rw [contents_eq h] at children
  obtain ⟨_,rfl,body⟩ := single children
  obtain ⟨_,_,_,rfl,inside⟩ := prod body
  have ok : Fits true _ := fits seq inside
  cases ok with
  | empty => exact False.elim (nonempty h inside.symm)
  | modules items => exact .body items

theorem script (parse : Text (Entry.script.config f) .Script [] src n)
    (punct : punctuation n.span) : Script n := by
  cases scriptForm parse punct with
  | empty => exact .empty
  | body items => exact .body (toItems items)

theorem module (parse : Text (Entry.module.config f) .Module [] src n)
    (punct : punctuation n.span) : Module n := by
  cases moduleForm parse punct with
  | empty => exact .empty
  | body items => exact .body items.items

/-- The source-level obligations in Coverage hold for every such input,
including malformed or unbalanced text and arbitrary trivia from the
alphabet. No depth bound, host restriction or parser budget is needed. -/
theorem coverage (p : Profile) (within : Within src) : Both p src := by
  refine ⟨⟨source_agreement _ _ within,?_⟩,source_agreement _ _ within,?_⟩
  · intro t ok
    exact SourceTranslation.scripts ok
      (script ok.parsed.text (from_source rfl ok.parsed.text within))
  · intro t ok
    exact SourceTranslation.modules ok
      (module ok.parsed.text (from_source rfl ok.parsed.text within))

end Ecma262.Runtime.SourceDecision.Blocks
