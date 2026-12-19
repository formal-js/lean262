module

public import Ecma262.Runtime.StatementAudit.Evidence

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ASI SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {nt : NT} {c : Config} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

def simpleKinds : List NT := [.EmptyStatement,.DebuggerStatement,.ExpressionStatement,.ThrowStatement]

/-- Virtual semicolons remain terminals of the grammar even after
the ASI mask has been applied to parent spans. -/
inductive Simple : NT → List Node → Prop
  | empty : Simple .EmptyStatement [.terminal endTokens]
  | debugger : Simple .DebuggerStatement [.terminal kw,.terminal endTokens]
  | expression : Simple .ExpressionStatement [.production .Expression u σ ys,.terminal endTokens]
  | thrown : Simple .ThrowStatement [.terminal kw,.production .Expression u σ ys,.terminal endTokens]

theorem Simple.raw (member : nt ∈ simpleKinds) (p : Licensed c nt ρ ts rest xs) :
    Simple nt xs := by
  obtain ⟨r,rule,_,_,d,forest⟩ := p
  generalize ts ++ rest = input at d forest
  simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · change _ ∈ rulesEmptyStatement at rule
    cases List.mem_singleton.mp rule
    cases d with
    | word _ last => cases last; rw [← forest]; exact .empty
  · change _ ∈ rulesDebuggerStatement at rule
    cases List.mem_singleton.mp rule
    cases d with
    | word _ tail =>
      cases tail with
      | word _ last => cases last; rw [← forest]; exact .debugger
  · change _ ∈ rulesExpressionStatement at rule
    cases List.mem_singleton.mp rule
    cases d with
    | look _ tail =>
      cases tail with
      | call _ _ _ _ ending =>
        cases ending with
        | word _ last => cases last; rw [← forest]; exact .expression
  · change _ ∈ rulesThrowStatement at rule
    cases List.mem_singleton.mp rule
    cases d with
    | word _ tail =>
      cases tail with
      | noLT _ inner =>
        cases inner with
        | call _ _ _ _ ending =>
          cases ending with
          | word _ last => cases last; rw [← forest]; exact .thrown

theorem Simple.refined (p : Simple nt xs) (step : RefinesChildren c xs ys) :
    Simple nt ys := by
  cases p with
  | empty =>
    cases step with
    | cons t u => cases t; cases u; exact .empty
  | debugger =>
    cases step with
    | cons t u =>
      cases t; cases u with
      | cons a b => cases a; cases b; exact .debugger
  | expression =>
    cases step with
    | cons t u =>
      cases u with
      | cons a b => cases a; cases b; cases t <;> exact .expression
  | thrown =>
    cases step with
    | cons k l =>
      cases k; cases l with
      | cons t u =>
        cases u with
        | cons a b => cases a; cases b; cases t <;> exact .thrown

theorem Simple.restore (p : Simple nt xs) (marks : List Bool)
    (eq : Node.production nt us ρ ys = restoreSpans marks (.production nt ts ρ xs)) : Simple nt ys := by
  cases p <;> cases eq <;> constructor

theorem Origin.simple (h : Origin c (.production nt ts ρ xs)) (m : nt ∈ simpleKinds) :
    Simple nt xs := by
  obtain ⟨_,_,_,_,_,p,step,eq⟩ := h.invert
  have form := Simple.raw m p
  simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    cases step with
    | unchanged => exact form.restore _ eq
    | production below => exact (form.refined below).restore _ eq
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context

end Ecma262.Runtime.StatementAudit
