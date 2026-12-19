module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
open Supplemental
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {c : Config} {x y lhs out : Node} {ts : Stream} {ρ : Env}
    {strict md web : Bool}

theorem parsed (p : Parse c nt args ts) : (root p).symbol = some nt := by
  cases p with | call _ _ _ _ rest => cases rest; rfl

/-- Only a bare chain of productions counts as a literal assignment
target. No parentheses, qualifier or arguments are transparent. -/
def one (nt : NT) (p : Node → Bool) : Node → Bool
  | .production k _ _ [child] => k == nt && p child
  | _ => false

def literal (n : Node) := n.symbol == some .ObjectLiteral || n.symbol == some .ArrayLiteral
def primary := one .PrimaryExpression literal
def member := one .MemberExpression primary
def newExpr := one .NewExpression member
def bare := one .LeftHandSideExpression newExpr

private theorem on_member (tag : x.symbol = some .MemberExpression) :
    isDestructuring x = member x := by
  cases x <;> simp only [Node.symbol,Option.some.injEq] at tag
  · contradiction
  · rfl
  · subst_vars
    unfold isDestructuring member primary
    rw [Node.fold]
    split <;> simp only [Node.production.injEq,reduceCtorEq,false_and] at * <;> try contradiction
    · rename_i h
      rw [h.2.2.2]; rfl
    · simp only [one]
      split <;> simp_all only [Node.production.injEq,List.cons.injEq,true_and]
      split <;> simp_all <;> grind

private theorem on_new (tag : x.symbol = some .NewExpression) :
    isDestructuring x = newExpr x := by
  cases x <;> simp only [Node.symbol,Option.some.injEq] at tag
  · contradiction
  · rfl
  · subst_vars
    rename_i t ρ xs
    cases xs with
    | nil => rfl
    | cons a as =>
      cases as with
      | cons => simp [isDestructuring,Node.fold,Node.foldChildren,newExpr,one] <;> split <;> simp_all
      | nil =>
        cases a with
        | terminal | token => rfl
        | production k t σ ys =>
          by_cases eq : k = .MemberExpression
          · subst k
            exact on_member (x := .production _ t σ ys) rfl
          · simp [isDestructuring,Node.fold,Node.foldChildren,newExpr,member,one,eq]
            split <;> simp_all

theorem raw_target (tag : x.symbol = some .LeftHandSideExpression) :
    isDestructuring x = bare x := by
  cases x <;> simp only [Node.symbol,Option.some.injEq] at tag
  · contradiction
  · rfl
  · subst_vars
    rename_i t ρ xs
    cases xs with
    | nil => rfl
    | cons a as =>
      cases as with
      | cons => simp [isDestructuring,Node.fold,Node.foldChildren,bare,one] <;> split <;> simp_all
      | nil =>
        cases a with
        | terminal | token => rfl
        | production k t σ ys =>
          by_cases eq : k = .NewExpression
          · subst k
            exact on_new (x := .production _ t σ ys) rfl
          · simp [isDestructuring,Node.fold,Node.foldChildren,bare,newExpr,one,eq]
            split <;> simp_all

private def Stable (c : Config) (p : Node → Bool) :=
  ∀ {x y}, Refines c x y → p x = p y

private theorem one_stable (nt : NT) (p : Node → Bool)
    (slot : nt ∈ [NT.LeftHandSideExpression,.NewExpression,.MemberExpression,.PrimaryExpression])
    (grouped : nt = .PrimaryExpression → p = literal)
    (next : Stable c p) : Stable c (one nt p) := by
  intro x y step
  cases step with
  | unchanged => rfl
  | production below =>
    cases below with
    | nil => rfl
    | cons head tail =>
      cases tail with
      | nil => simp only [one,next head]
      | cons => rfl
  | grouping cv tag parse sub =>
    by_cases eq : nt = .PrimaryExpression
    · rw [grouped eq]
      simp [one,literal,tag,← sub.symbol,parsed]; rfl
    · have e : (NT.PrimaryExpression == nt) = false := by simp [Ne.symm eq]
      simp [one,e]
  | assignment cv tag used parse sub rest =>
    have off {k : NT} {b a : List Node} {z : Node} (ctx : assignmentContext k b z a = true)
        (xs : List Node) (t : Stream) (σ : Env) : one nt p (.production k t σ xs) = false := by
      have ne : k ≠ nt := by
        rintro rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at slot
        rcases slot with rfl|rfl|rfl|rfl <;> simp [assignmentContext] at ctx
      have e : (k == nt) = false := beq_eq_false_iff_ne.mpr ne
      rcases xs with _|⟨_,_|_⟩ <;> simp only [one,e,Bool.false_and,Bool.and_false]
    rw [off used,off used]
  | _ =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at slot
    rcases slot with rfl|rfl|rfl|rfl <;> rfl

/-- Refining a child of a bare literal cannot discharge the obligation
on its parent. Conversely a grouped literal cannot acquire one. -/
theorem bare_stable (step : Refines c x y) : bare x = bare y := by
  apply one_stable _ _ (by simp) (by simp) _ step
  apply one_stable _ _ (by simp) (by simp)
  apply one_stable _ _ (by simp) (by simp)
  apply one_stable _ _ (by simp) (by simp)
  intro x y ref
  simp only [literal,ref.symbol]

end Ecma262.Grammar.PatternEarlyAudit
