module

public import Ecma262.Runtime.SourceAgreement.Localization.Requests

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar Supplemental

def goals : List NT :=
  [.ParenthesizedExpression,.CallMemberExpression,.AwaitExpression,.ArrowFormalParameters,
   .AsyncArrowHead,.AwaitUsingDeclarationHead,.AssignmentPattern]

/-- Only these argument forms occur at actual replacement sites. -/
inductive Expected : NT → List Argument → Prop
  | parens : Expected .ParenthesizedExpression (arrowArgs env)
  | call : Expected .CallMemberExpression (arrowArgs env)
  | awaited {env : Env} : Expected .AwaitExpression [if env .Yield then .on .Yield else .off .Yield]
  | arrow : Expected .ArrowFormalParameters (arrowArgs env)
  | asyncArrow : Expected .AsyncArrowHead []
  | declaration : Expected .AwaitUsingDeclarationHead []
  | assignment : Expected .AssignmentPattern (arrowArgs env)

theorem Expected.member (h : Expected nt args) : nt ∈ goals := by cases h <;> decide

/-- The original parent uniquely determines whether the child must be
reparsed and, when it must, the exact supplemental goal and arguments. -/
def Child (c : Config) (req : Option Request) (i : Nat) (x y : Node) : Prop :=
  match req with
  | none => Refines c x y
  | some r =>
    if r.index = i then
      r.cover = x ∧ Expected r.goal r.args ∧ ∃ p : r.Parse c, Refines c (root p) y
    else Refines c x y

private theorem ordinary {i : Nat} (h : RefinesChildren c xs ys)
    (left : xs[i]? = some x) (right : ys[i]? = some y) : Refines c x y := by
  cases h with
  | nil => simp at left
  | cons step tail =>
    cases i with
    | zero => cases left;cases right;exact step
    | succ i => exact ordinary tail left right

private theorem replacement (before : List Node)
    (member : Expected goal args) (parse : Parse c goal args cover.span)
    (sub : Refines c (root parse) new) (rest : RefinesChildren c after out)
    (selected : request parent = some ⟨before.length,cover,goal,args⟩)
    (left : (before ++ cover :: after)[i]? = some x)
    (right : (before ++ new :: out)[i]? = some y) : Child c (request parent) i x y := by
  rw [selected,Child]
  by_cases prior : i < before.length
  · rw [List.getElem?_append_left prior] at left right
    cases left.symm.trans right
    rw [ite_eq_right (Nat.ne_of_lt prior).symm]
    exact .unchanged
  have le := Nat.le_of_not_gt prior
  rw [List.getElem?_append_right le] at left right
  cases eq : i - before.length with
  | zero =>
    rw [eq] at left right
    cases left;cases right
    have same : before.length = i := by omega
    rw [ite_eq_left same]
    exact ⟨rfl,member,parse,sub⟩
  | succ j =>
    rw [eq] at left right
    have ne : before.length ≠ i := by omega
    rw [ite_eq_right ne]
    exact ordinary rest (i := j) left right

theorem child (h : FullyRefines c raw out)
    (left : raw.children[i]? = some x) (right : out.children[i]? = some y) :
    Child c (request raw) i x y := by
  obtain ⟨r,full⟩ := h
  have done := ((complete_iff _).mp full).1
  cases r with
  | unchanged =>
    cases left.symm.trans right
    rw [done]
    exact Refines.unchanged
  | production below =>
    rw [no_request below done]
    exact ordinary below left right
  | grouping _ kind p sub | callMember _ kind p sub | awaitExpression _ kind p sub
  | arrow _ kind p sub =>
    exact replacement [] (by constructor) p sub .nil (by simp [request,kind]) left right
  | asyncArrow _ kind _ p sub body =>
    exact replacement [] .asyncArrow p sub (.cons .unchanged (.cons body .nil))
      (by simp [request,kind]) left right
  | awaitUsing _ kind p other =>
    exact replacement [] .declaration p .unchanged (.cons other (.cons .unchanged .nil))
      (by simp [request,kind]) left right
  | assignment _ _ ok p sub rest =>
    exact replacement _ .assignment p sub rest (assignment_request ok) left right

end Ecma262.Runtime.SourceAgreement.Localization
