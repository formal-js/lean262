module

public import Ecma262.Runtime.ExpressionCoverage.Total.ScriptEntry
public import Ecma262.Runtime.ExpressionCoverage.Total.ExpandClear

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)
open SourceCode

theorem cleared : Cleared ctx := fun site safe plain => expand_clear site safe plain

theorem expressionCoverage (site : Site ctx x) : Script.covers x = true :=
  expressions cleared site

theorem itemCoverage (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) {} = false) :
    Nested.accepts (.production .StatementListItem ts ρ xs) = true :=
  item cleared site safe

namespace Scripts

theorem first {ev : Node → Prop} (site : Site ctx x) (shape : StatementAudit.Chain c ev .StatementListItem x)
    (safe : Labels.inspect .nesting x {} = false) : direct x = true := by
  cases shape <;> exact entryPoint cleared site safe

theorem sequence {ev : Node → Prop} (site : Site ctx x) (shape : StatementAudit.Items c ev x)
    (safe : Labels.inspect .nesting x {} = false) : direct x = true := by
  induction shape with
  | first one =>
    apply lifted (by decide)
    intro y mem
    cases List.mem_singleton.mp mem
    exact first (site.down ⟨[0],rfl⟩) one (Bool.or_eq_false_iff.mp safe).1
  | more prior one ih =>
    apply lifted (by decide)
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp safe
    intro y mem
    rcases List.mem_cons.mp mem with rfl|last
    · exact ih (site.down ⟨[0],rfl⟩) a
    · cases List.mem_singleton.mp last
      exact first (site.down ⟨[1],rfl⟩) one (Bool.or_eq_false_iff.mp b).1

variable {r : Realm} {opts : Options} {src : Source}

theorem covers (ok : Accepted .script (sourceFeatures r opts) src x) :
    StatementAudit.Fragment.covers x = true := by
  have site := Nested.rootScript ok
  refine Bool.and_eq_true_iff.mpr ⟨expressionCoverage site,?_⟩
  cases StatementAudit.source ok.parsed with
  | empty => rfl
  | body items =>
    have safe := noJump (StatementAudit.labels_checked ok)
    apply lifted (by decide)
    intro y mem
    cases List.mem_singleton.mp mem
    apply lifted (by decide)
    intro y mem
    cases List.mem_singleton.mp mem
    exact sequence (site.down ⟨[0,0],rfl⟩) items
      (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp safe).1).1

/-- Every accepted Script translates, without a separate syntactic
coverage premise or a successful compiler run as a hypothesis. -/
theorem translated (ok : Accepted .script (sourceFeatures r opts) src x) :
    ∃ body, translatedScript r opts (StatementAudit.base r) x = .ok body :=
  StatementAudit.Fragment.translated ok (covers ok)

theorem stored {h : Heap} {id : Nat}
    (ok : Accepted .script (sourceFeatures r opts) src x)
    (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ h', Runs δ h (parseScript r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,x,host⟩ :=
  StatementAudit.Fragment.stored ok (covers ok) free δ host

end Scripts
end Ecma262.Runtime.ExpressionCoverage.Total
