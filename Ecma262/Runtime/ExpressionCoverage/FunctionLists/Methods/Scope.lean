module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Inputs
public import Ecma262.Runtime.ExpressionCoverage.Directive.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {entry : Entry} {features : Features} {src : Source} {n x core : Node}
  {k : MethodDefinitionAudit.Kind} {p : Parts} {ctx : Context}

def methodBody (x : Node) : Bool :=
  x.symbol == some .MethodDefinition &&
    (Grammar.Classes.definition x).children.reverse[1]?.any (body Nested.accepts)

theorem methodBody_iff (d : Definition k x core p) :
    methodBody x = true ↔ body Nested.accepts (p.code k) = true := by
  cases d <;> rename_i nest layout <;> cases layout <;> first | contradiction | rfl

theorem old_method (yes : Directive.methodBody x = true) : methodBody x = true := by
  obtain ⟨tag,test⟩ := Bool.and_eq_true_iff.mp yes
  refine Bool.and_eq_true_iff.mpr ⟨tag,?_⟩
  cases h : (Grammar.Classes.definition x).children.reverse[1]? <;> rw [h] at test
  · contradiction
  exact Nested.included (includes_series test)

private theorem ordinary_scope (ok : CheckedTree entry features src n)
    (pos : Within n x) (test : ordinary Nested.accepts x = true) : checkScope x = .ok () := by
  obtain ⟨_,found⟩ := pos
  have checked := ok.checks
  have complete := ok.complete
  unfold checkTreeMode at checked
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at checked
  obtain ⟨_,query⟩ := Classes.mode_at found
    (entry.origin.initial n) false
  have localOK := checked_at checked.2.2 found query
  unfold ordinary at test
  split at test <;> first | contradiction | exact localOK

theorem body_scope_at (ok : CheckedTree entry features src n)
    (pos : Within n x) (test : body Nested.accepts x = true) : checkScope x = .ok () := by
  unfold body at test
  split at test
  all_goals first | exact ordinary_scope ok pos test | skip
  all_goals
    have checked := ordinary_scope ok (pos.child (.head _)).position test
    unfold ordinary at test
    split at test <;> first | contradiction | exact checked

private theorem ordinary_labels (auth : Flow.Certified ctx x)
    (test : ordinary Nested.accepts x = true) : validLabelsFor ctx.cfg x = true := by
  apply auth.labels (.self _)
  unfold ordinary at test
  split at test <;> first | contradiction | exact .inl rfl

theorem body_labels (auth : Flow.Certified ctx x)
    (test : body Nested.accepts x = true) : validLabelsFor ctx.cfg x = true := by
  unfold body at test
  split at test
  all_goals first | exact ordinary_labels auth test | skip
  all_goals
    have seen := ordinary_labels (auth.down ((Within.self _).child (.head _)).position) test
    unfold validLabelsFor validLabels containsDuplicateLabels containsUndefinedBreakTarget
      containsUndefinedContinueTarget at seen ⊢
    rename_i span params code
    generalize hx : Node.production _ span params [code] = target
    have eq (q : Labels.Check) : Labels.inspect q target {} = Labels.inspect q code {} := by
      subst target; exact Bool.or_false _
    simp only [eq]; exact seen

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
