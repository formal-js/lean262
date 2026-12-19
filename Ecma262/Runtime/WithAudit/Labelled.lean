module

public import Ecma262.Grammar.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WithAudit
open Grammar

/-- The finite, nonempty chain of labels in IsLabelledFunction. The
only possible leaf is a direct LabelledItem : FunctionDeclaration,
not a declaration enclosed by a block or an intervening statement. -/
inductive Chain : Node → Prop
  | statement (label : Chain (.production .LabelledStatement l σ body)) :
      Chain (.production .Statement ts ρ [.production .LabelledStatement l σ body])
  | label (item : Chain (.production .LabelledItem t σ body)) :
      Chain (.production .LabelledStatement ts ρ
        [.production .LabelIdentifier n η name,.terminal [colon],.production .LabelledItem t σ body])
  | nested (stmt : Chain (.production .Statement t σ body)) :
      Chain (.production .LabelledItem ts ρ [.production .Statement t σ body])
  | declaration :
      Chain (.production .LabelledItem ts ρ [.production .FunctionDeclaration t σ body])

private def Correct : Node → Prop
  | .production nt ts ρ ns =>
    nt ∈ [NT.Statement,.LabelledStatement,.LabelledItem] →
      (isLabelledFunction (.production nt ts ρ ns) = true ↔ Chain (.production nt ts ρ ns))
  | _ => True

variable {c : Config} {ρ : Env} {ts rest span : Stream} {r : Grammar.Rule}
    {nt : NT} {ns : List Node} {body : List Atom}

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem statement (rule : r ∈ rulesStatement)
    (d : Derivation c (productions c) ρ r.rhs ts rest)
    (ih : ∀ n ∈ d.forest, Correct n) : Correct (.production .Statement span ρ d.forest) := by
  simp only [rulesStatement,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals
    cases d
    rename_i next
    cases next
    simp only [Derivation.forest] at *
    intro _
    first
    | exact ⟨fun h => False.elim (Bool.false_ne_true h),fun h => nomatch h⟩
    | skip

  have child := ih _ (.head _)
  unfold Correct at child
  specialize child (by decide)
  rw [isLabelledFunction,Node.fold,Node.foldChildren,Node.foldChildren]
  simp only [Node.symbol,List.any_cons,List.any_nil,Bool.or_false,id_eq]
  unfold isLabelledFunction at child
  exact ⟨fun flag => .statement (child.mp flag),fun
    | .statement label => child.mpr label⟩

private theorem item (rule : r ∈ rulesLabelledItem)
    (d : Derivation c (productions c) ρ r.rhs ts rest)
    (ih : ∀ n ∈ d.forest, Correct n) : Correct (.production .LabelledItem span ρ d.forest) := by
  simp only [rulesLabelledItem,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  all_goals
    cases d
    rename_i next
    cases next
    simp only [Derivation.forest] at *
    intro _
  · have child := ih _ (.head _)
    unfold Correct at child
    specialize child (by decide)
    rw [isLabelledFunction,Node.fold,Node.foldChildren,Node.foldChildren]
    simp only [Node.symbol,Node.children,List.any_cons,List.any_nil,Bool.or_false,id_eq]
    unfold isLabelledFunction at child
    exact ⟨fun flag => .nested (child.mp flag),fun
      | .nested stmt => child.mpr stmt⟩
  · exact ⟨fun _ => .declaration,fun _ => rfl⟩

private theorem label (rule : r ∈ rulesLabelledStatement)
    (d : Derivation c (productions c) ρ r.rhs ts rest)
    (ih : ∀ n ∈ d.forest, Correct n) :
    Correct (.production .LabelledStatement span ρ d.forest) := by
  simp only [rulesLabelledStatement,List.mem_singleton] at rule
  cases rule
  cases d with
  | call _ _ _ _ colon =>
    cases colon with
    | word _ rhs =>
      cases rhs with
      | call _ _ _ _ done =>
        cases done
        simp only [Derivation.forest] at *
        intro _
        have child := ih _ (.tail _ (.tail _ (.head _)))
        unfold Correct at child
        specialize child (by decide)
        rw [isLabelledFunction,Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,
          Node.foldChildren]
        simp only [Node.symbol,List.any_cons,List.any_nil,Bool.or_false,id_eq]
        unfold isLabelledFunction at child
        exact ⟨fun flag => .label (child.mp flag),fun
          | .label item => child.mpr item⟩


private theorem correct_call (rule : r ∈ productions c nt)
    (d : Derivation c (productions c) ρ r.rhs ts rest)
    (ih : ∀ n ∈ d.forest, Correct n) : Correct (.production nt span ρ d.forest) := by
  intro symbol
  simp only [List.mem_cons,List.not_mem_nil,or_false] at symbol
  rcases symbol with rfl|rfl|rfl
  · exact statement (span := span) rule d ih (by decide)
  · exact label (span := span) rule d ih (by decide)
  · exact item (span := span) rule d ih (by decide)

private theorem correct_forest (d : Derivation c (productions c) ρ body ts rest) :
    ∀ n ∈ d.forest, Correct n := by
  induction d with
  | done => simp [Derivation.forest]
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih
  | call rule _ sub _ _ inner more =>
    exact List.forall_mem_cons.mpr ⟨correct_call rule sub inner,more⟩
  | word _ _ ih | chars _ _ ih | char _ _ ih | token _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨True.intro,ih⟩

theorem chain_iff (d : Parse c .Statement params ts) :
    isLabelledFunction (root d) = true ↔ Chain (root d) := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    exact correct_call (span := _) rule sub (correct_forest sub) (by decide)

/-- The result applies directly to the statement child of any generated
with production, under its actual grammatical parameters and token suffix. -/
theorem body_chain (d : Parse c .WithStatement params ts)
    (child : Node.production .Statement span ρ ns ∈ (root d).children) :
    isLabelledFunction (.production .Statement span ρ ns) = true ↔
      Chain (.production .Statement span ρ ns) := by
  cases d with
  | call _ _ sub _ more =>
    cases more
    exact correct_forest sub _ child (by decide)

end Ecma262.Runtime.WithAudit
