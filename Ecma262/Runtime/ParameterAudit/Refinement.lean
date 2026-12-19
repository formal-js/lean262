module

public import Ecma262.Runtime.ParameterAudit.Grammar
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ASI

variable {c : Config} {nt : NT} {raw tree x y z : Node} {ts : Stream} {ρ : Env} {f : Frame}

private def regular := roots ++ [.BindingElement,.BindingRestElement,.SingleNameBinding]

private theorem changes {xs : List Node} (level : nt ∈ regular)
    (change : Refines c (.production nt ts ρ xs) tree) :
    ∃ ys, tree = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  simp only [regular,roots,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases change with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem one (level : nt ∈ regular)
    (change : Refines c (.production nt ts ρ [x]) tree) :
    ∃ a, tree = .production nt ts ρ [a] ∧ Refines c x a := by
  obtain ⟨_,rfl,below⟩ := changes level change
  cases below with
  | cons a z => cases z; exact ⟨_,rfl,a⟩

private theorem two (level : nt ∈ regular)
    (change : Refines c (.production nt ts ρ [x,y]) tree) :
    ∃ a b, tree = .production nt ts ρ [a,b] ∧ Refines c x a ∧ Refines c y b := by
  obtain ⟨_,rfl,below⟩ := changes level change
  cases below with
  | cons a next =>
    cases next with
    | cons b z => cases z; exact ⟨_,_,rfl,a,b⟩

private theorem three (level : nt ∈ regular)
    (change : Refines c (.production nt ts ρ [x,y,z]) tree) :
    ∃ a b d, tree = .production nt ts ρ [a,b,d] ∧ Refines c x a ∧ Refines c y b ∧ Refines c z d := by
  obtain ⟨_,rfl,below⟩ := changes level change
  cases below with
  | cons a next =>
    cases next with
    | cons b last =>
      cases last with
      | cons d z => cases z; exact ⟨_,_,_,rfl,a,b,d⟩

private theorem restore1 (mask : List Bool) :
    restoreSpans mask (.production nt ts ρ [x]) =
      .production nt (written mask ts) ρ [restoreSpans mask x] := rfl

private theorem restore2 (mask : List Bool) :
    restoreSpans mask (.production nt ts ρ [x,y]) =
      .production nt (written mask ts) ρ [restoreSpans mask x,restoreSpans (mask.drop x.span.length) y] := rfl

private theorem restore3 (mask : List Bool) :
    restoreSpans mask (.production nt ts ρ [x,y,z]) =
      .production nt (written mask ts) ρ [restoreSpans mask x,restoreSpans (mask.drop x.span.length) y,
        restoreSpans ((mask.drop x.span.length).drop y.span.length) z] := rfl

private theorem leaf (change : Refines c (f.node nt) tree) (mask : List Bool) :
    ∃ g : Frame, restoreSpans mask tree = g.node nt := by
  rcases f with ⟨ts,ρ,ns⟩
  unfold Frame.node at change
  cases change <;> exact ⟨⟨_,_,_⟩,rfl⟩

private theorem Element.restore (shape : Element f)
    (change : Refines c (f.node .BindingElement) tree) (mask : List Bool) :
    ∃ g : Frame, restoreSpans mask tree = g.node .BindingElement ∧ Element g := by
  cases shape with
  | named id =>
    obtain ⟨_,rfl,next⟩ := one (nt := .BindingElement) (by decide) change
    obtain ⟨_,rfl,ident⟩ := one (by decide) next
    obtain ⟨g,eq⟩ := leaf ident mask
    rw [restore1,restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.named g⟩
  | defaultName id init =>
    obtain ⟨_,rfl,next⟩ := one (nt := .BindingElement) (by decide) change
    obtain ⟨a,_,rfl,ident,expr⟩ := two (by decide) next
    obtain ⟨g,eq⟩ := leaf ident mask
    obtain ⟨e,act⟩ := leaf expr (mask.drop a.span.length)
    rw [restore1,restore2,act,eq]
    exact ⟨⟨_,_,_⟩,rfl,.defaultName g e⟩
  | pattern p =>
    obtain ⟨_,rfl,pat⟩ := one (nt := .BindingElement) (by decide) change
    obtain ⟨g,eq⟩ := leaf pat mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.pattern g⟩
  | defaultPattern p init =>
    obtain ⟨a,_,rfl,pat,expr⟩ := two (nt := .BindingElement) (by decide) change
    obtain ⟨g,eq⟩ := leaf pat mask
    obtain ⟨e,act⟩ := leaf expr (mask.drop a.span.length)
    rw [restore2,act,eq]
    exact ⟨⟨_,_,_⟩,rfl,.defaultPattern g e⟩

private theorem Rest.restore (shape : Rest f)
    (change : Refines c (f.node .BindingRestElement) tree) (mask : List Bool) :
    ∃ g : Frame, restoreSpans mask tree = g.node .BindingRestElement ∧ Rest g := by
  cases shape
  all_goals
    obtain ⟨a,_,rfl,dots,pat⟩ := two (nt := .BindingRestElement) (by decide) change
    obtain ⟨g,eq⟩ := leaf pat (mask.drop a.span.length)
    rw [restore2,eq]
    cases dots
  · exact ⟨⟨_,_,_⟩,rfl,.named g (by assumption)⟩
  · exact ⟨⟨_,_,_⟩,rfl,.pattern g (by assumption)⟩

private theorem arrowChild (kind : x.symbol = some .BindingIdentifier ∨
    x.symbol = some .ArrowFormalParameters)
    (change : Refines c (.production .ArrowParameters ts ρ [x]) tree) :
    ∃ a, tree = .production .ArrowParameters ts ρ [a] ∧ Refines c x a := by
  generalize eq : [x] = ns at change
  cases change with
  | unchanged => cases eq; exact ⟨_,rfl,.unchanged⟩
  | production below =>
    cases eq
    cases below with
    | cons a z => cases z; exact ⟨_,rfl,a⟩
  | arrow _ bad => cases List.cons.inj eq |>.1; rw [bad] at kind; simp at kind
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

/-- Nested expressions may themselves require arbitrary supplemental
parses. Restoring the original spans preserves parameter boundaries. -/
theorem Layout.restore (shape : Layout nt f)
    (change : Refines c (f.node nt) tree) (mask : List Bool) :
    Form nt (restoreSpans mask tree) := by
  induction shape generalizing tree mask with
  | formal elem =>
    obtain ⟨_,rfl,step⟩ := one (nt := .FormalParameter) (by decide) change
    obtain ⟨_,eq,ready⟩ := elem.restore step mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.formal ready⟩
  | rest binding =>
    obtain ⟨_,rfl,step⟩ := one (nt := .FunctionRestParameter) (by decide) change
    obtain ⟨_,eq,ready⟩ := binding.restore step mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.rest ready⟩
  | empty =>
    obtain ⟨_,rfl,below⟩ := changes (nt := .FormalParameters) (by decide) change
    cases below
    exact ⟨⟨_,_,[]⟩,rfl,.empty⟩
  | more _ comma _ ih jh | withRest _ comma _ ih jh =>
    obtain ⟨a,b,_,rfl,first,sep,last⟩ := three (by decide) change
    obtain ⟨_,eq,prior⟩ := ih first mask
    obtain ⟨_,lastEq,item⟩ := jh last ((mask.drop a.span.length).drop b.span.length)
    rw [restore3,lastEq,eq]
    cases sep
    first | exact ⟨⟨_,_,_⟩,rfl,.more prior comma item⟩ | exact ⟨⟨_,_,_⟩,rfl,.withRest prior comma item⟩
  | trailing _ comma ih =>
    obtain ⟨_,_,rfl,first,sep⟩ := two (by decide) change
    obtain ⟨_,eq,prior⟩ := ih first mask
    rw [restore2,eq]
    cases sep
    exact ⟨⟨_,_,_⟩,rfl,.trailing prior comma⟩
  | parens left _ right ih =>
    obtain ⟨a,_,_,rfl,l,mid,u⟩ := three (by decide) change
    obtain ⟨_,eq,inner⟩ := ih mid (mask.drop a.span.length)
    rw [restore3,eq]
    cases l; cases u
    exact ⟨⟨_,_,_⟩,rfl,.parens left inner right⟩
  | asyncHead kw _ ih =>
    obtain ⟨a,_,rfl,word,next⟩ := two (by decide) change
    obtain ⟨_,eq,inner⟩ := ih next (mask.drop a.span.length)
    rw [restore2,eq]
    cases word
    exact ⟨⟨_,_,_⟩,rfl,.asyncHead kw inner⟩
  | arrow _ ih =>
    obtain ⟨_,rfl,next⟩ := arrowChild (.inr rfl) change
    obtain ⟨_,eq,inner⟩ := ih next mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.arrow inner⟩
  | direct id =>
    obtain ⟨_,rfl,next⟩ := arrowChild (.inl rfl) change
    obtain ⟨g,eq⟩ := leaf next mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.direct g⟩
  | asyncId id =>
    obtain ⟨_,rfl,next⟩ := one (by decide) change
    obtain ⟨g,eq⟩ := leaf next mask
    rw [restore1,eq]
    exact ⟨⟨_,_,_⟩,rfl,.asyncId g⟩
  | first _ ih | onlyRest _ ih | plain _ ih | unique _ ih | setter _ ih =>
    obtain ⟨_,rfl,child⟩ := one (by decide) change
    obtain ⟨_,eq,item⟩ := ih child mask
    rw [restore1,eq]
    first
    | exact ⟨⟨_,_,_⟩,rfl,.first item⟩
    | exact ⟨⟨_,_,_⟩,rfl,.onlyRest item⟩
    | exact ⟨⟨_,_,_⟩,rfl,.plain item⟩
    | exact ⟨⟨_,_,_⟩,rfl,.unique item⟩
    | exact ⟨⟨_,_,_⟩,rfl,.setter item⟩

private theorem unresolved (kind : x.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
    (complete : fullyRefined (.production .ArrowParameters ts ρ [x]) = true) : False := by
  have clear := (Supplemental.complete_iff _).mp complete
  simp [Supplemental.request,kind] at clear

theorem covered (kind : x.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
    (change : Refines c (.production .ArrowParameters ts ρ [x]) tree)
    (complete : fullyRefined tree = true) (mask : List Bool) :
    Form .ArrowParameters (restoreSpans mask tree) := by
  generalize eq : [x] = ns at change
  cases change with
  | unchanged => cases eq; exact (unresolved kind complete).elim
  | production below =>
    cases eq
    cases below with
    | cons step z =>
      cases z
      rw [step.symbol] at kind
      exact (unresolved kind complete).elim
  | arrow _ _ parse sub =>
    obtain ⟨_,eq,shape⟩ := generated parse (by decide)
    rw [eq] at sub
    obtain ⟨_,new,formals⟩ := shape.restore sub mask
    rw [restore1,new]
    exact ⟨⟨_,_,_⟩,rfl,.arrow formals⟩
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem fromText (d : RefinedText c nt args source tree)
    (goal : nt ∈ roots ∨ nt = .ArrowParameters) : Form nt tree := by
  cases d with
  | parsed _ parse _ refined =>
    obtain ⟨step,complete⟩ := refined
    rcases goal with standard|rfl
    · obtain ⟨_,eq,shape⟩ := generated parse standard
      rw [eq] at step
      exact shape.restore step _
    rcases arrow_cases parse with ⟨_,eq,shape⟩|⟨_,_,eq,kind⟩
    · rw [eq] at step
      exact shape.restore step _
    · rw [eq] at step
      exact covered kind step complete _

end Ecma262.Runtime.ParameterAudit
