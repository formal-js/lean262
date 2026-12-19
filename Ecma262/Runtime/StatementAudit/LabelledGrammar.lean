module

public import Ecma262.Runtime.StatementAudit.Layout
public import Ecma262.Runtime.StatementAudit.SiteInfo
public import Ecma262.Runtime.LabelAudit.Compiler
public import Ecma262.Runtime.StatementAudit.Hoistable

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open LabelAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

variable {kind : LabelAudit.Kind} {tree idNode body : Node}

/-- A function chosen by the Annex B rule has no Default parameter,
and must come from the actual named declaration row, before refinement. -/
inductive RawItem (c : Config) : LabelAudit.Kind → Node → Prop
  | statement {ts rest : Stream} {ρ : Env} {xs : List Node}
      (row : Licensed c .Statement ρ ts rest xs) (off : ρ .Return = false) :
      RawItem c .statement (.production .Statement ts ρ xs)
  | declaration {ts rest : Stream} {ρ : Env} {xs : List Node} (row : Licensed c .FunctionDeclaration ρ ts rest xs)
      (named : ρ .Default = false) (noReturn : ρ .Return = false) :
      RawItem c .declaration (.production .FunctionDeclaration ts ρ xs)

private theorem itemShape (rule : row ∈ rulesLabelledItem)
    (p : Derivation c (productions c) ρ row.rhs ts us) (off : ρ .Return = false) :
    ∃ (k : LabelAudit.Kind), ∃ st σ ns, p.forest = [.production k.goal st σ ns] ∧
      RawItem c k (.production k.goal st σ ns) := by
  simp only [rulesLabelledItem,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases p with
    | call mem enabled sub check last =>
      cases last
      exact ⟨.statement,_,_,_,rfl,.statement ⟨_,mem,enabled,check,sub,rfl⟩ off⟩
  · cases p with
    | call mem enabled sub check last =>
      cases last
      exact ⟨.declaration,_,_,_,rfl,.declaration ⟨_,mem,enabled,check,sub,rfl⟩ rfl rfl⟩

theorem raw (p : Licensed c .LabelledStatement ρ ts us xs) (off : ρ .Return = false) :
    ∃ kind idNode body, LabelAudit.Layout kind (.production .LabelledStatement ts ρ xs) idNode body ∧
      RawItem c kind body := by
  obtain ⟨rule,m,_,_,d,rfl⟩ := p
  generalize ts ++ us = stream at d
  change _ ∈ rulesLabelledStatement at m
  cases List.mem_singleton.mp m
  cases d with
  | call _ _ _ _ delim =>
    cases delim with
    | word colon rest =>
      cases rest with
      | call itemRule _ item _ done =>
        cases done
        simp only [Derivation.forest]
        obtain ⟨k,_,_,_,shape,itemOK⟩ := itemShape itemRule item off
        rw [shape]
        exact ⟨k,_,_,.mk (by simp [spelling,colon]),itemOK⟩

def Named (c : Config) (kind : LabelAudit.Kind) (child : Node) : Prop :=
  match kind with
  | .statement => Chain c (Origin c) .Statement child
  | .declaration => ∃ ts ρ xs,
    child = .production .FunctionDeclaration ts ρ xs ∧ Origin c child ∧ ρ .Default = false

private theorem named (p : RawItem c kind body) (step : Refines c body y) (mask : List Bool) :
    Named c kind (restoreSpans mask y) := by
  cases p with
  | statement row off =>
    exact (StatementAudit.generated (.inl (by decide)) row ⟨off,by decide⟩).restored step mask
  | declaration row ok off =>
    have origin : Origin c (restoreSpans mask y) :=
      ⟨_,_,_,.licensed row (by decide) off,step,rfl⟩
    cases step <;> exact ⟨_,_,_,rfl,origin,ok⟩

private theorem children (proof : Refines c (.production nt ts ρ xs) y)
    (choice : nt = .LabelledStatement ∨ nt = .LabelledItem) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  rcases choice with rfl|rfl
  all_goals
    cases proof with
    | unchanged => exact ⟨_,rfl,StatementAudit.unchanged _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

private theorem retain (proof : Refines c (.production nt ts ρ xs) y) :
    ∃ ys, y = .production nt ts ρ ys := by
  cases proof <;> exact ⟨_,rfl⟩

theorem restored (layout : LabelAudit.Layout kind tree idNode body)
    (p : RawItem c kind body) (step : Refines c tree y) (mask : List Bool) :
    ∃ x z, LabelAudit.Layout kind (restoreSpans mask y) x z ∧ Named c kind z := by
  cases layout with
  | mk colon =>
    obtain ⟨_,rfl,steps⟩ := children step (.inl rfl)
    cases steps with
    | cons label steps =>
      obtain ⟨_,rfl⟩ := retain label
      cases steps with
      | cons word steps =>
        cases word
        cases steps with
        | cons item done =>
          cases done
          obtain ⟨_,rfl,kids⟩ := children item (.inr rfl)
          cases kids with
          | cons only done =>
            cases done
            obtain ⟨_,rfl⟩ := retain only
            exact ⟨_,_,.mk colon,named p only _⟩

theorem generated (origin : Origin c (.production .LabelledStatement ts ρ xs)) :
    ∃ kind idNode body, LabelAudit.Layout kind (.production .LabelledStatement ts ρ xs)
      idNode body ∧ Named c kind body := by
  have off : ρ .Return = false := by
    obtain ⟨_,_,_,h,step,eq⟩ := origin
    cases h with
    | licensed _ _ no => cases step <;> cases eq <;> exact no
  obtain ⟨_,_,_,_,mask,p,step,h⟩ := origin.invert
  obtain ⟨kind,_,_,layout,item⟩ := raw p off
  rw [h]
  exact ⟨kind,restored layout item step mask⟩

theorem shape (req : Request r n y s .LabelledStatement) :
    ∃ kind idNode body, LabelAudit.Layout kind s.tree idNode body ∧ Named (base r) kind body := by
  obtain ⟨_,_,_,eq⟩ := req.production
  have origin := req.original
  rw [eq] at origin ⊢
  exact generated origin

end Ecma262.Runtime.StatementAudit.Labelled
