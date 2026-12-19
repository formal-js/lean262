module

public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open Grammar

/-- Positions are reversed paths from the template site, as in the
Script translator. A trailing comma does not introduce an argument. -/
structure Element where
  tree : Node
  path : List Nat
  spread : Bool

inductive Layout : Node → List Nat → List Element → Prop where
  | single :
    Layout (.production .ArgumentList ts ρ [x]) path [⟨x,0::path,false⟩]
  | spread (ellipsis : spelling e = [46,46,46]) :
    Layout (.production .ArgumentList ts ρ [.terminal e,x]) path [⟨x,1::path,true⟩]
  | more (prior : Layout left (0::path) args) (comma : spelling c = [44]) :
    Layout (.production .ArgumentList ts ρ [left,.terminal c,x]) path
      (args ++ [⟨x,2::path,false⟩])
  | moreSpread (prior : Layout left (0::path) args) (comma : spelling c = [44])
      (ellipsis : spelling e = [46,46,46]) :
    Layout (.production .ArgumentList ts ρ [left,.terminal c,.terminal e,x]) path
      (args ++ [⟨x,3::path,true⟩])
  | empty (openParen : spelling l = [40]) (closeParen : spelling u = [41]) :
    Layout (.production .Arguments ts ρ [.terminal l,.terminal u]) path []
  | parens (openParen : spelling l = [40]) (list : Layout inner (1::path) args)
      (closeParen : spelling u = [41]) :
    Layout (.production .Arguments ts ρ [.terminal l,inner,.terminal u]) path args
  | trailing (openParen : spelling l = [40]) (list : Layout inner (1::path) args)
      (comma : spelling c = [44]) (closeParen : spelling u = [41]) :
    Layout (.production .Arguments ts ρ [.terminal l,inner,.terminal c,.terminal u]) path args

def Assignments (elements : List Element) : Prop :=
  ∀ arg ∈ elements, arg.tree.symbol = some .AssignmentExpression

theorem pushed (before : Assignments items) (last : Element)
    (ok : last.tree.symbol = some .AssignmentExpression) :
    Assignments (items ++ [last]) := by
  intro x mem
  rcases List.mem_append.mp mem with prev | final
  · exact before x prev
  · cases List.mem_singleton.mp final
    exact ok

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem generated_list (rule : r ∈ productions c .ArgumentList)
    (d : Derivation c (productions c) ρ atoms tokens rest) (eq : atoms = r.rhs) (ts : Stream) (path : List Nat) :
    ∃ args, Layout (.production .ArgumentList ts ρ d.forest) path args ∧ Assignments args := by
  change r ∈ rulesArgumentList at rule
  induction d generalizing r ts path
  all_goals simp only [rulesArgumentList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case call rule' _ sub _ more ih _ =>
    rcases rule with rfl | rfl | rfl | rfl <;> cases eq
    · cases more
      exact ⟨_,.single,by intro x mem; cases List.mem_singleton.mp mem; rfl⟩
    · obtain ⟨args,prior,ok⟩ := ih rfl _ (0::path) rule'
      cases more with
      | word c next =>
        cases next with
        | call _ _ _ _ endList =>
          cases endList
          exact ⟨_,.more prior (by simp [spelling,c]),pushed ok _ rfl⟩
    · obtain ⟨args,prior,ok⟩ := ih rfl _ (0::path) rule'
      cases more with
      | word c next =>
        cases next with
        | word e next =>
          cases next with
          | call _ _ _ _ endList =>
            cases endList
            exact ⟨_,.moreSpread prior (by simp [spelling,c]) (by simp [spelling,e]),pushed ok _ rfl⟩
  case word e next _ =>
    rcases rule with rfl | rfl | rfl | rfl <;> cases eq
    cases next with
    | call _ _ _ _ endList =>
      cases endList
      exact ⟨_,.spread (by simp [spelling,e]),by intro x mem; cases List.mem_singleton.mp mem; rfl⟩
  all_goals rcases rule with rfl | rfl | rfl | rfl <;> cases eq

theorem argumentList (d : Parse c .ArgumentList params tokens) (path : List Nat) :
    ∃ args, Layout (root d) path args ∧ Assignments args := by
  cases d with
  | call rule _ sub _ endList =>
    cases endList
    exact generated_list rule sub rfl _ path

private theorem generated_args (rule : r ∈ productions c .Arguments)
    (sub : Derivation c (productions c) ρ r.rhs tokens rest) (ts : Stream) (path : List Nat) :
    ∃ args, Layout (.production .Arguments ts ρ sub.forest) path args ∧ Assignments args := by
  change _ ∈ rulesArguments at rule
  simp only [rulesArguments,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl | rfl
  · cases sub with
    | word l next =>
      cases next with
      | word u done =>
        cases done
        exact ⟨_,.empty (by simp [spelling,l]) (by simp [spelling,u]),by intro _ h; cases h⟩
  · cases sub with
    | word l next =>
      cases next with
      | call rule _ sub _ afterList =>
        obtain ⟨args,prior,ok⟩ := generated_list rule sub rfl _ (1::path)
        cases afterList with
        | skip next =>
          cases next with
          | word u done =>
            cases done
            exact ⟨_,.parens (by simp [spelling,l]) prior (by simp [spelling,u]),ok⟩
        | take next =>
          cases next with
          | word c next =>
            cases next with
            | word u done =>
              cases done
              exact ⟨_,.trailing (by simp [spelling,l]) prior (by simp [spelling,c])
                (by simp [spelling,u]),ok⟩

theorem generated (d : Parse c .Arguments params tokens) (path : List Nat) :
    ∃ args, Layout (root d) path args ∧ Assignments args := by
  cases d with
  | call rule _ sub _ endList =>
    cases endList
    exact generated_args rule sub _ path

end Ecma262.Runtime.ArgumentAudit
