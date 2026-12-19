module

public import Ecma262.Runtime.StatementAudit.Labelled
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open LabelAudit
variable {kind : LabelAudit.Kind} {tree idNode body : Node}
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

/-- Arbitrarily many labels ending in a function with an empty body,
ordinary identifier parameters and optional identifier rest parameter. -/
inductive Plain : Node → Prop
  | function {tree idNode body : Node} (layout : LabelAudit.Layout .declaration tree idNode body)
      (plain : Hoistable.Plain body) : Plain tree
  | more {tree idNode inner : Node} {ts : Stream} {ρ : Env}
      (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ [inner]))
      (nested : Plain inner) : Plain tree

theorem Plain.tag (p : Plain tree) : tree.symbol = some .LabelledStatement := by
  cases p with
  | function l | more l => cases l; rfl

theorem same (a : LabelAudit.Layout kind tree idNode body)
    (b : LabelAudit.Layout k₂ tree id₂ body₂) :
    kind = k₂ ∧ body = body₂ := by
  have eq := Option.some.inj (a.positions.2.2.1.symm.trans b.positions.2.2.1)
  subst body₂
  have tags := Option.some.inj (a.positions.2.2.2.symm.trans b.positions.2.2.2)
  cases kind <;> cases k₂ <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem Plain.down (p : Plain tree)
    (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ [body])) :
    Plain body := by
  cases p with
  | function l => cases (same layout l).1
  | more l nested => cases (same layout l).2; exact nested

theorem Plain.route (p : Plain tree) (steps : Route tree startPath x path) : Plain x := by
  induction steps with
  | first => exact p
  | next _ layout _ ih => exact ih.down layout

theorem ready_plain (p : Plain s.tree) : Ready r opts n y s k := by
  intro x path steps kind idNode body layout _ _ _
  cases p.route steps with
  | function l empty =>
    obtain ⟨rfl,rfl⟩ := same l layout
    exact Hoistable.plain_operands empty
  | more l nested =>
    obtain ⟨rfl,rfl⟩ := same l layout
    rintro ⟨_,_,nt,_,_,_,eq,diff⟩
    cases eq
    exact False.elim (diff (Option.some.inj nested.tag))

theorem local_plain (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (p : Plain s.tree) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req rfl (ready_plain p)

end Ecma262.Runtime.StatementAudit.Labelled
