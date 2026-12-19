module

public import Ecma262.Runtime.Conformance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode

variable {δ : Dispatch} {h : Heap} {tree : Node} {cfg : Config} {args : List Argument}
    {goal : NT} {source : JSString}

private def patterns (annexB : Bool) (node : Node) : Prop :=
  node.fold fun here below => match here with
    | .token .RegularExpressionLiteral .. => RegExp.isValidRegularExpressionLiteral annexB here
    | _ => ∀ p ∈ below, p

private theorem checked_patterns {annexB : Bool} (node : Node) (ok : patterns annexB node) :
    ∀ literal ∈ Conformance.regularExpressions node,
      RegExp.isValidRegularExpressionLiteral annexB literal := by
  induction node using Supplemental.childrenInduction with
  | step n ih =>
    have sub (children : List Node)
        (valid : ∀ p ∈ children.map (patterns annexB), p)
        (runs : ∀ c ∈ children, patterns annexB c →
          ∀ l ∈ Conformance.regularExpressions c, RegExp.isValidRegularExpressionLiteral annexB l) :
        ∀ l ∈ (children.map Conformance.regularExpressions).flatten,
          RegExp.isValidRegularExpressionLiteral annexB l := by
      intro l mem
      obtain ⟨xs,atChild,inside⟩ := List.mem_flatten.mp mem
      obtain ⟨c,member,rfl⟩ := List.mem_map.mp atChild
      exact runs c member (valid _ (List.mem_map_of_mem member)) l inside
    cases n with
    | terminal => simp [Conformance.regularExpressions,Node.fold]
    | production nt span env cs =>
      unfold patterns at ok
      unfold Conformance.regularExpressions
      rw [Node.fold,Supplemental.fold_children] at ok ⊢
      exact sub cs ok ih
    | token nt t cs =>
      by_cases re : nt = .RegularExpressionLiteral
      · subst nt
        intro l inList
        have eq : l = .token .RegularExpressionLiteral t cs := List.mem_singleton.mp inList
        cases eq
        exact ok
      · unfold patterns at ok
        unfold Conformance.regularExpressions
        rw [Node.fold,Supplemental.fold_children] at ok ⊢
        split at ok
        · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
        split
        · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
        exact sub cs ok ih

/-- The regular expression commands consume actual grammar evidence,
including regexps in nested syntax. No assumption about a parser oracle
or dispatch implementation is needed. -/
theorem validated {web json : Bool} (accepted : ValidExpressions cfg web json tree) :
    Runs δ h (validateLiterals cfg.annexB tree) h (.ok ()) := by
  suffices go : ∀ xs : List Node, (∀ lit ∈ xs, RegExp.isValidRegularExpressionLiteral cfg.annexB lit) →
      Runs δ h (do
        for literal in xs do
          unless ← Program.issue (.literalValid cfg.annexB literal) do
            return ← .raise .syntaxError) h (.ok ()) from
    go _ (fun l m => checked_patterns tree accepted.2 l (mem_literalOrder.mp m))
  intro xs
  induction xs with
  | nil => exact fun _ => .done
  | cons x xs ih =>
    intro checks
    simp only [List.forIn_cons]
    exact .step (.validLiteral (checks _ (.head _))) (ih (fun l m => checks l (.tail _ m)))

theorem parse_success {mode : Config} {web json : Bool}
    (accepted : ASI.RefinedText cfg goal args (UTF16.stringToCodePoints source) tree)
    (patternsOk : ValidExpressions mode web json tree)
    (legacy : mode.annexB = cfg.annexB) :
    Runs δ h (parseGoal cfg goal args source) h (.ok tree) := by
  refine .step (.parse accepted) ?_
  simp only [Program.bind,accepted.ready,ite_true]
  have checked : Runs δ h (validateLiterals cfg.annexB tree) h (.ok ()) := by
    rw [← legacy]
    exact validated patternsOk
  exact Runs.bind_normal checked .done

theorem parse_rejected (bad : Executes δ h
    (.parse cfg goal args (UTF16.stringToCodePoints source)) h (.ok none)) :
    Runs δ h (parseGoal cfg goal args source) h (.error (.fault .syntaxError)) :=
  .step bad .done

/-- Connect the three independent accepted ASI parses and their static
checks to the executable checks at the dynamic syntax-extension site. -/
theorem dynamic_check {kind : DynamicKind} {parameters : List JSString} {text : JSString}
    {src : DynamicSource kind parameters text} {params body expr : Node} {features : Features}
    (accepted : DynamicAccepted features src params body expr) :
    Runs δ h (Conformance.checkDynamic features src) h (.ok ()) := by
  unfold Conformance.checkDynamic
  apply Runs.bind_normal (parse_success accepted.parameterParse accepted.parametersPatterns rfl)
  rw [accepted.standaloneParametersValid]
  apply Runs.bind_normal (show Runs δ h (checkSourceResult (.ok ())) h (.ok ()) from .done)
  apply Runs.bind_normal (parse_success accepted.bodyParse accepted.bodyPatterns rfl)
  simp only [accepted.bodyValid]
  apply Runs.bind_normal (parse_success accepted.expressionParse accepted.expressionPatterns rfl)
  simp only [accepted.expressionValid,accepted.privateNames,ite_true]
  exact .done

end Ecma262.Runtime.DynamicAudit
