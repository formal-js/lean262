module

public import Ecma262.Grammar.Chart.AllParses
public import Ecma262.Grammar.Chart.Refine

@[expose] public section

namespace Ecma262.Grammar.Chart.Refinement.Total

/-- The only symbols that can be replaced by one of the supplemental
constructors of Refines. The surrounding raw tree need not have come
from a parser. Its recorded spans can be arbitrary. -/
def replaceable : NT → Bool
  | .CoverParenthesizedExpressionAndArrowParameterList
  | .CoverCallExpressionAndAsyncArrowHead
  | .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | .LeftHandSideExpression => true
  | _ => false

def top (nt : NT) (ts : Stream) : Nat :=
  if replaceable nt then ts.length + 1 else 0

/- Lexical subtrees do not recurse in Refines. A token can itself be
replaced if a caller supplies one with a cover symbol. -/
mutual
def budget : Node → Nat
  | .terminal _ => 0
  | .token nt t _ => top nt [t]
  | .production nt ts _ xs => max (top nt ts) (forestBudget xs)
termination_by structural x => x

def forestBudget : List Node → Nat
  | [] => 0
  | x::xs => max (budget x) (forestBudget xs)
termination_by structural xs => xs
end

mutual
def height : Node → Nat
  | .terminal _ | .token .. => 1
  | .production _ _ _ xs => forestHeight xs + 1
termination_by structural x => x

def forestHeight : List Node → Nat
  | [] => 0
  | x::xs => max (height x) (forestHeight xs)
termination_by structural xs => xs
end

theorem budget_le {n : Node} {xs : List Node} (mem : n ∈ xs) : budget n ≤ forestBudget xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [forestBudget]
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem height_le {n : Node} {xs : List Node} (mem : n ∈ xs) : height n ≤ forestHeight xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [forestHeight]
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem height_pos (n : Node) : 0 < height n := by
  cases n <;> simp [height]

theorem cover_budget {x : Node} {nt : NT} (sym : x.symbol = some nt)
    (kind : replaceable nt = true) : x.span.length < budget x := by
  cases x with
  | terminal => contradiction
  | token nt t xs => cases sym; simp [budget,top,kind,Node.span]
  | production nt ts env xs =>
    cases sym
    simp only [budget,top,kind,↓reduceIte,Node.span]
    exact Nat.le_max_left _ _

variable {c : Config} {ρ : Env} {ts rest : Stream} {body : List Atom} {g : NT → List Rule}

theorem consumed (d : Derivation c g ρ body ts rest) : rest.length ≤ ts.length := by
  obtain ⟨part,eq⟩ := d.suffix
  simp [eq]

theorem top_le (nt : NT) (ts : Stream) : top nt ts ≤ ts.length + 1 := by
  unfold top; split <;> omega

/-- Each syntactic child uses at most the matched part. This also
handles nullable productions, optional atoms and lexical tokens. -/
theorem forest_bound (d : Derivation c g ρ body ts rest) :
    forestBudget d.forest + rest.length ≤ ts.length + 1 := by
  induction d with
  | done => simp [Derivation.forest,forestBudget]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    simp only [Derivation.forest,forestBudget,budget,List.length_append,List.length_cons]
    omega
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih
  | @call nt _ _ _ part _ _ _ _ _ _ _ tail inside after =>
    have := consumed tail
    have := top_le nt part
    simp only [Derivation.forest,forestBudget,budget,List.length_append] at *
    omega
  | @token _ nt _ _ _ _ t _ tail _ after =>
    have := consumed tail
    have := top_le nt [t]
    simp only [Derivation.forest,forestBudget,budget,List.length_cons,List.length_nil] at *
    omega

inductive Leading : NT → Prop
  | parens : Leading .ParenthesizedExpression
  | arrow : Leading .ArrowFormalParameters
  | asyncArrow : Leading .AsyncArrowHead
  | awaited : Leading .AwaitExpression
  | args : Leading .Arguments
  | array : Leading .ArrayAssignmentPattern
  | object : Leading .ObjectAssignmentPattern

def startsWithWord (r : Rule) :=
  match r.rhs with | .word _ :: _ => true | _ => false

variable {nt : NT} {args : List Argument} {rule : Rule}

/-- In a rule beginning with a terminal token, all eligible descendant
covers lie after that first token. -/
theorem leading_body (tag : Leading nt) (mem : rule ∈ productions c nt)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    forestBudget d.forest + rest.length ≤ ts.length ∧ rest.length < ts.length := by
  have all : (productions c nt).all startsWithWord = true := by cases tag <;> rfl
  have head := List.all_eq_true.mp all _ mem
  have aux {body : List Atom} {w : List Nat}
      (inner : Derivation c (productions c) ρ (.word w :: body) ts rest) :
      forestBudget inner.forest + rest.length ≤ ts.length ∧ rest.length < ts.length := by
    cases inner with
    | word _ tail =>
      have := forest_bound tail
      have := consumed tail
      simp only [Derivation.forest,forestBudget,budget,List.length_cons]
      omega
  obtain ⟨_,rhs,_⟩ := rule
  unfold startsWithWord at head
  dsimp only at head d
  split at head
  · exact aux d
  · contradiction

theorem leading_call (tag : Leading nt)
    (d : Derivation c (productions c) ρ [.call nt args] ts rest) :
    forestBudget d.forest + rest.length ≤ ts.length ∧ rest.length < ts.length := by
  cases d with
  | call mem _ sub _ tail =>
    cases tail
    obtain ⟨bound,pos⟩ := leading_body tag mem sub
    have no : replaceable nt = false := by cases tag <;> rfl
    simp only [Derivation.forest,forestBudget,budget,top,no,Bool.false_eq_true,↓reduceIte,
      List.length_append] at *
    omega

/-- A single-child AssignmentPattern goes through one more named
production before its opening brace or bracket. -/
theorem pattern_body (mem : rule ∈ productions c .AssignmentPattern)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    forestBudget d.forest + rest.length ≤ ts.length := by
  change rule ∈ rulesAssignmentPattern at mem
  simp only [rulesAssignmentPattern,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (leading_call .object d).1
  · exact (leading_call .array d).1

/-- Arguments consumes at least its opening parenthesis, so the member
expression is shorter even though the rule itself starts with a call. -/
theorem call_body (mem : rule ∈ productions c .CallMemberExpression)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    forestBudget d.forest + rest.length ≤ ts.length := by
  change rule ∈ rulesCallMemberExpression at mem
  simp only [rulesCallMemberExpression,List.mem_singleton] at mem
  subst rule
  cases d with
  | call _ _ sub _ tail =>
    obtain ⟨bound,pos⟩ := leading_call .args tail
    have hd := forest_bound sub
    simp only [Derivation.forest,budget,forestBudget,top,replaceable,
      Bool.false_eq_true,↓reduceIte,List.length_append] at *
    omega

inductive Goal : NT → Prop
  | parens : Goal .ParenthesizedExpression
  | arrow : Goal .ArrowFormalParameters
  | call : Goal .CallMemberExpression
  | asyncArrow : Goal .AsyncArrowHead
  | awaited : Goal .AwaitExpression
  | pattern : Goal .AssignmentPattern

theorem replacement_bound (tag : Goal nt) (d : Parse c nt args ts) :
    budget (root d) ≤ ts.length := by
  cases d with
  | @call _ _ _ _ part _ _ _ mem _ sub _ tail =>
    cases tail
    have no : replaceable nt = false := by cases tag <;> rfl
    have h : forestBudget sub.forest + 0 ≤ (part ++ ([] : Stream)).length := by
      cases tag with
      | parens => exact (leading_body .parens mem sub).1
      | arrow => exact (leading_body .arrow mem sub).1
      | asyncArrow => exact (leading_body .asyncArrow mem sub).1
      | awaited => exact (leading_body .awaited mem sub).1
      | call => exact call_body mem sub
      | pattern => exact pattern_body mem sub
    simpa only [root,budget,top,no,Bool.false_eq_true,↓reduceIte,Nat.zero_max,Nat.add_zero] using h

end Ecma262.Grammar.Chart.Refinement.Total
