module

public import Ecma262.Runtime.ExpressionCoverage.Arguments
public import Ecma262.Runtime.ArgumentAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arguments
open Grammar ArgumentAudit ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {ctx : Context} {k : NT} {x y : Node} {path : List Nat}
    {args other : List Element}

/-- The same argument tree at the same path has a single ordered list
of sites, including the spread flags. -/
theorem unique (first : Layout x path args) (second : Layout x path other) : args = other := by
  induction first generalizing other with
  | single | spread | empty => cases second; rfl
  | more _ _ ih | moreSpread _ _ _ ih =>
    cases second
    exact congrArg (· ++ [_]) (ih (by assumption))
  | parens _ _ _ ih | trailing _ _ _ _ ih => cases second; exact ih (by assumption)

private theorem separate (layout : Layout x (0::path) args) (i : Nat) (ne : i ≠ 0)
    (a : Element) (m : a ∈ args) : a.path ≠ i :: path := by
  obtain ⟨pos,eq,_⟩ := address layout m
  rw [eq]
  intro bad
  have wrong : pos.reverse ++ [0] = [i] :=
    List.append_cancel_right (bs := path) (by simpa using bad)
  have tail := congrArg List.getLast? wrong
  simp at tail
  exact ne tail.symm

/-- Even identical assignment trees cannot share a template site across
two argument positions. A trailing comma introduces no further site. -/
theorem distinct (layout : Layout x path args) : (args.map Element.path).Nodup := by
  induction layout with
  | single | spread | empty => simp
  | more prev _ ih | moreSpread prev _ _ ih =>
    rw [List.map_append,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro addr mem right rightMem
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
    cases List.mem_singleton.mp rightMem
    exact separate prev _ (by decide) a m
  | parens _ _ _ ih | trailing _ _ _ _ ih => exact ih

theorem shape (input : Input ctx k x) (kind : k = .Arguments ∨ k = .ArgumentList)
    (path : List Nat) : Form ctx x path := by
  rcases kind with rfl|rfl
  · exact form input path
  · obtain ⟨_,_,_,rfl⟩ := input.shape
    exact listForm input path

theorem Operand.input (witness : Operand x y) (input : Input ctx k x)
    (kind : k = .Arguments ∨ k = .ArgumentList) : Input ctx .AssignmentExpression y := by
  obtain ⟨path,_,a,layout,mem,rfl⟩ := witness
  obtain ⟨_,other,valid⟩ := shape input kind path
  cases unique layout other
  exact valid a mem

/-- The very same expressions obtained by translating the operands are
those used by the evaluation relation, for each heap, dispatch, and
normal or abrupt outcome. -/
theorem evaluation (input : Input ctx k x) (kind : k = .Arguments ∨ k = .ArgumentList)
    (more : Ready ctx x) (path : List Nat) :
    ∃ args f, Layout x path args ∧ (args.map Element.path).Nodup ∧
      Compiles ctx.realm ctx.opts ctx.cfg f args ∧
      (∀ a ∈ args, Metadata ctx a.tree (f a)) ∧
      translateBody ctx.realm ctx.cfg ctx.opts x path = .ok (.part (.arguments (args.map (item f)))) ∧
      ∀ δ, Evaluates δ ctx.realm ctx.opts ctx.cfg x path =
        arguments δ ctx.realm (IR.Arg.denoteAll ctx.realm (args.map (item f))) [] := by
  obtain ⟨args,f,layout,_,compiled,metadata⟩ := outputs (shape input kind path) more
  have complete := input.valid.complete
  have ready : runtimeCoversReady x = true := by
    rw [runtimeCoversReady_eq]
    rwa [Supplemental.normalize_complete complete]
  exact ⟨_,_,layout,distinct layout,compiled,metadata,layout.compiled ready compiled,
    layout.execution ready compiled⟩

end Ecma262.Runtime.ExpressionCoverage.Arguments
