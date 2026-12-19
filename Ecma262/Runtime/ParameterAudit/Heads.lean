module

public import Ecma262.Runtime.ParameterAudit.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax
open DeclarationAudit (compile children_cons children_nil terminal)

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {ts l u w : Stream} {ρ : Env} {nt : NT} {xs : Frame} {ps : List Parameter}

private theorem require_unique (strict : Bool) (ps : List Parameter) :
    (if validParameterNames strict true ps then Except.ok (Piece.params ps)
      else .error Syntax.Gap.syntaxError) = checked true ps := by
  rw [checked_eq]
  simp [requiresUniqueParameterNames]

theorem Compiled.unique (child : Compiled r opts cfg (0::path) .FormalParameters xs ps) :
    Compiled r opts cfg path .UniqueFormalParameters ⟨ts,ρ,[xs.node .FormalParameters]⟩ ps := by
  refine ⟨⟨child.bound,child.simple,?_,trivial⟩,?_⟩
  · change (formalItems (xs.node .FormalParameters) ++ []).map requiredItem = _
    rw [List.append_nil]; exact child.shape
  · have left := child.program
    unfold checked at left
    split at left
    · rename_i invalid
      have dup := (Bool.and_eq_true _ _).mp invalid
      erw [compile_node (nt := .UniqueFormalParameters) (by decide)
        (child_error (xs := []) left)]
      change Except.error Syntax.Gap.syntaxError = checked true ps
      simp [checked,dup.2]
    · erw [compile_node (nt := .UniqueFormalParameters) (by decide) (children_cons left children_nil)]
      exact require_unique _ _

theorem Compiled.setter (child : Compiled r opts cfg (0::path) .FormalParameter xs ps) :
    Compiled r opts cfg path .PropertySetParameterList ⟨ts,ρ,[xs.node .FormalParameter]⟩ ps := by
  refine ⟨⟨child.bound,child.simple,?_,trivial⟩,?_⟩
  · change (formalItems (xs.node .FormalParameter) ++ []).map requiredItem = _
    rw [List.append_nil]; exact child.shape
  · have first : compile r opts cfg (0::path) (xs.node .FormalParameter) = .ok (.params ps) :=
      child.program
    erw [compile_node (nt := .PropertySetParameterList) (by decide) (children_cons first children_nil)]
    exact require_unique _ _

theorem Compiled.parens (child : Compiled r opts cfg (1::path) .UniqueFormalParameters xs ps) :
    Compiled r opts cfg path .ArrowFormalParameters
      ⟨ts,ρ,[.terminal l,xs.node .UniqueFormalParameters,.terminal u]⟩ ps := by
  refine ⟨⟨child.bound,child.simple,?_,trivial⟩,?_⟩
  · change (formalItems (xs.node .UniqueFormalParameters) ++ []).map requiredItem = _
    rw [List.append_nil]; exact child.shape
  · have first : compile r opts cfg (1::path) (xs.node .UniqueFormalParameters) =
        checked true ps := child.program
    change compile _ _ _ _ _ = checked true ps
    unfold checked at first ⊢
    split at first <;> rename_i eq
    · erw [compile_node (nt := .ArrowFormalParameters) (by decide)
        (tail_error terminal (child_error (xs := [.terminal u]) first)),ite_eq_left eq]
      rfl
    · erw [compile_node (nt := .ArrowFormalParameters) (by decide)
        (children_cons terminal (children_cons first (children_cons terminal children_nil))),
        ite_eq_right eq]
      rfl

theorem Compiled.arrow (shape : Layout .ArrowFormalParameters xs)
    (child : Compiled r opts cfg (0::path) .ArrowFormalParameters xs ps) :
    Compiled r opts cfg path .ArrowParameters ⟨ts,ρ,[xs.node .ArrowFormalParameters]⟩ ps := by
  refine ⟨⟨child.bound,?_,?_,trivial⟩,?_⟩
  · cases shape; exact child.simple
  · change (formalItems (xs.node .ArrowFormalParameters) ++ []).map requiredItem = _
    rw [List.append_nil]; exact child.shape
  · have first : compile r opts cfg (0::path) (xs.node .ArrowFormalParameters) =
        checked true ps := child.program
    unfold checked at first
    split at first
    · rename_i eq
      erw [compile_arrow (.inr rfl) (child_error (xs := []) first)]
      change Except.error Syntax.Gap.syntaxError = checked true ps
      rw [checked,ite_eq_left eq]
    · erw [compile_arrow (.inr rfl) (children_cons first children_nil)]
      exact require_unique _ _

theorem Compiled.asyncHead (shape : Layout .ArrowFormalParameters xs)
    (child : Compiled r opts cfg (1::path) .ArrowFormalParameters xs ps) :
    Compiled r opts cfg path .AsyncArrowHead ⟨ts,ρ,[.terminal w,xs.node .ArrowFormalParameters]⟩ ps := by
  refine ⟨⟨child.bound,?_,?_,trivial⟩,?_⟩
  · cases shape; exact child.simple
  · change (formalItems (xs.node .ArrowFormalParameters) ++ []).map requiredItem = _
    rw [List.append_nil]; exact child.shape
  · have first : compile r opts cfg (1::path) (xs.node .ArrowFormalParameters) =
        checked true ps := child.program
    unfold checked at first
    split at first
    · rename_i eq
      erw [compile_node (nt := .AsyncArrowHead) (by decide)
        (tail_error terminal (child_error (xs := []) first))]
      change Except.error Syntax.Gap.syntaxError = checked true ps
      rw [checked,ite_eq_left eq]
    · erw [compile_node (nt := .AsyncArrowHead) (by decide)
        (children_cons terminal (children_cons first children_nil))]
      exact require_unique _ _

/-- The operand translations are the only compiler inputs required here.
In particular, no parameter-list early error has been ruled out. -/
theorem Layout.compiles (shape : Layout nt xs)
    (ok : inputs r opts cfg path (xs.node nt)) :
    ∃ ps, Compiled r opts cfg path nt xs ps := by
  induction shape generalizing path with
  | formal elem => exact element elem ok
  | rest binding => exact rest_element binding ok
  | empty => exact ⟨_,ParameterAudit.empty⟩
  | first _ ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.first⟩
  | more _ _ _ first last =>
    obtain ⟨_,x⟩ := first ok.1
    obtain ⟨_,y⟩ := last ok.2.2.1
    exact ⟨_,x.more y⟩
  | onlyRest _ ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.onlyRest⟩
  | plain _ ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.plain⟩
  | trailing _ comma ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.trailing comma⟩
  | withRest _ comma _ first last =>
    obtain ⟨_,x⟩ := first ok.1
    obtain ⟨_,y⟩ := last ok.2.2.1
    exact ⟨_,x.withRest comma y⟩
  | unique _ ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.unique⟩
  | setter _ ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.setter⟩
  | parens _ _ _ ih =>
    obtain ⟨_,x⟩ := ih ok.2.1
    exact ⟨_,x.parens⟩
  | arrow formals ih =>
    obtain ⟨_,x⟩ := ih ok.1
    exact ⟨_,x.arrow formals⟩
  | direct => exact arrow_id (.inl rfl) ok
  | asyncId => exact arrow_id (.inr rfl) ok
  | asyncHead _ formals ih =>
    obtain ⟨_,x⟩ := ih ok.2.1
    exact ⟨_,x.asyncHead formals⟩

end Ecma262.Runtime.ParameterAudit
