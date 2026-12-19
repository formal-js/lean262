import Ecma262.Runtime.SourceAgreement.Theorem

namespace Checks.InternalAgreement
open Ecma262 Runtime Grammar Runtime.SourceAgreement Localization

variable {c : Config} {src : Source} {args : List Argument}

theorem dynamic_parameters (k : SourceCode.DynamicKind)
    (p : ASI.RefinedText c .FormalParameters k.parameterFlags src x)
    (q : ASI.RefinedText c .FormalParameters k.parameterFlags src y) : x = y :=
  Internal.unique SourceAgreement.fixed rfl rfl p q

theorem dynamic_body (k : SourceCode.DynamicKind)
    (p : ASI.RefinedText c k.bodyGoal k.bodyFlags src x)
    (q : ASI.RefinedText c k.bodyGoal k.bodyFlags src y) : x = y :=
  Internal.unique SourceAgreement.fixed (by cases k <;> rfl) (by cases k <;> rfl) p q

theorem dynamic_expression (k : SourceCode.DynamicKind)
    (p : ASI.RefinedText c k.expressionGoal [] src x)
    (q : ASI.RefinedText c k.expressionGoal [] src y) : x = y :=
  Internal.unique SourceAgreement.fixed (by cases k <;> rfl) (by cases k <;> rfl) p q

theorem expression_reader :
    Runner.chartReader 0 c .Expression args src = Runner.chartReader 200000 c .Expression args src :=
  Internal.readers SourceAgreement.fixed rfl rfl _ _

theorem cache (entries : List Runner.Entry)
    (hit : Runner.lookup c .Script [] src entries = some verdict) :
    Runner.chartReader 0 c .Script [] src = .ok verdict := by
  have same := Internal.cached SourceAgreement.fixed (c := c) (goal := .Script) (args := []) (src := src)
    rfl rfl 0 entries
  rw [hit] at same
  exact same

theorem command (δ : Dispatch) (eval : Runner.Evaluate δ)
    (s : Runner.Supply) (heap : Heap) (k : SourceCode.DynamicKind) :
    Runner.normal (Runner.command δ eval {s with reader := Runner.chartReader 0}
      heap (.parse c k.bodyGoal k.bodyFlags src)) =
    Runner.normal (Runner.command δ eval {s with reader := Runner.chartReader 200000, parses := [], parseIndex := .empty}
      heap (.parse c k.bodyGoal k.bodyFlags src)) :=
  Internal.independent SourceAgreement.fixed (by cases k <;> rfl) (by cases k <;> rfl) 0 200000 δ eval s
    {s with parses := [], parseIndex := .empty} heap

theorem inspection (p : Conformance.Profile) (src : Source) :
    Internal.once SourceAgreement.fixed .module p.features src (SourceDecision.modules p) 200000 =
      SourceDecision.inspect .module p.features src (SourceDecision.modules p) 0 :=
  Internal.once_eq SourceAgreement.fixed _ _ _ _ _ _

/-- Including the separate NativeFunction grammar would invalidate
the corresponding root-uniqueness statement. -/
theorem external_exception (c : Config) :
    ¬∀ (goal : NT), LexicalAudit.syntactic goal → ∀ args ts, UniqueGoal c goal args ts := by
  intro all
  exact fork_iff.mp (Native.ambiguous c) (all .NativeFunction rfl _ _)

end Checks.InternalAgreement
