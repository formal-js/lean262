module

public import Ecma262.Grammar.ParseFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

namespace Supplemental

/-- A residual supplemental obligation in a candidate tree. A path
locates the production issuing the request. Request.index identifies
the covered child whose *augmented* span must be parsed. -/
inductive Pending : Node → List Nat → Request → Prop
  | here (found : request node = some r) : Pending node [] r
  | childAt (child : node.children[i]? = some sub) (pending : Pending sub path r) :
      Pending node (i :: path) r

theorem fold_children (nodes : List Node) (step : Node → List α → α) :
    Node.foldChildren step nodes = nodes.map (Node.fold step) := Ecma262.Grammar.foldChildren_map nodes step

theorem complete_iff (node : Node) :
    fullyRefined node = true ↔
      request node = none ∧ ∀ sub ∈ node.children, fullyRefined sub = true := by
  cases node <;> simp only [fullyRefined,Node.fold,fold_children,Node.children,
    Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,List.mem_map,id_eq] <;> simp

theorem childrenInduction {P : Node → Prop}
    (step : ∀ n, (∀ x ∈ n.children, P x) → P n) (n : Node) : P n := by
  induction n using Node.rec (motive_2 := fun xs => ∀ x ∈ xs, P x) with
  | terminal => exact step _ (by simp [Node.children])
  | token _ _ _ ih | production _ _ _ _ ih => exact step _ ih
  | nil _ h => cases h
  | cons x xs ih rest y h =>
    rcases List.mem_cons.mp h with rfl|mem
    · exact ih
    · exact rest _ mem

theorem Pending.incomplete (h : Pending tree path r) : fullyRefined tree = false := by
  apply Bool.eq_false_iff.mpr
  induction h with
  | here found =>
    intro ready
    rw [(complete_iff _).mp ready |>.1] at found
    contradiction
  | childAt child _ ih =>
    intro ready
    exact ih ((complete_iff _).mp ready |>.2 _ (List.mem_of_getElem? child))

theorem pending_iff (tree : Node) :
    (∃ path r, Pending tree path r) ↔ fullyRefined tree = false := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.incomplete
  · induction tree using childrenInduction with
    | step node ih =>
      intro failed
      cases found : request node with
      | some r => exact ⟨[],r,.here found⟩
      | none =>
        have bad : node.children.all fullyRefined = false := by
          apply Bool.eq_false_iff.mpr
          intro all
          exact Bool.noConfusion (failed.symm.trans
            ((complete_iff node).mpr ⟨found,List.all_eq_true.mp all⟩))
        obtain ⟨sub,mem,no⟩ := List.all_eq_false.mp bad
        obtain ⟨i,atIndex⟩ := List.getElem?_of_mem mem
        obtain ⟨path,r,pending⟩ := ih _ mem (Bool.eq_false_iff.mpr no)
        exact ⟨i :: path,r,.childAt atIndex pending⟩

/-- Every permitted choice of cover replacements leaves an outstanding
request. The path is in the resulting tree, not the discarded cover.
Thus it can traverse any depth of newly parsed replacement syntax. -/
def Exhausted (c : Config) (raw : Node) : Prop :=
  ∀ tree, Refines c raw tree → ∃ path r, Pending tree path r

theorem exhausted_iff :
    Exhausted c raw ↔ ¬ ∃ tree, FullyRefines c raw tree := by
  constructor
  · rintro bad ⟨tree,h⟩
    exact Bool.noConfusion (((pending_iff tree).mp (bad tree h.refines)).symm.trans h.complete)
  · intro bad tree refines
    exact (pending_iff tree).mpr (Bool.eq_false_iff.mpr (fun ready => bad ⟨tree,refines,ready⟩))

theorem Exhausted.original (bad : Exhausted c raw) : ∃ path r, Pending raw path r :=
  bad raw .unchanged

theorem ready_unchanged (ready : fullyRefined tree = true) : FullyRefines c tree tree :=
  ⟨.unchanged,ready⟩

end Supplemental

/-- Primary syntax succeeded. Every legal lexing, ASI decision and
grammar derivation has only incomplete refinements. A single failed
choice would not justify a source-level SyntaxError. -/
structure SupplementalFailure (c : Config) (goal : NT) (args : List Argument)
    (source : Source) : Prop where
  primary : ∃ tree, TextDerivation c goal args source tree
  exhausted : ∀ {gs original marks tokens},
    ASI.Lexed c goal args [] (goal == .Script || goal == .Module) [] gs source original marks →
    ∀ parse : Parse c goal args tokens,
      ASI.Steps c goal args [] original tokens marks (ASI.roles .other parse) →
      Supplemental.Exhausted c (root parse)

theorem ASI.RefinedText.derivation (p : ASI.RefinedText c goal args source tree) :
    TextDerivation c goal args source tree := .asi p.text

theorem SupplementalFailure.iff_no_refinement :
    SupplementalFailure c goal args source ↔
      (∃ tree, TextDerivation c goal args source tree) ∧
      ¬ ∃ tree, ASI.RefinedText c goal args source tree := by
  constructor
  · intro bad
    refine ⟨bad.primary,?_⟩
    rintro ⟨_,⟨lex,parse,steps,ready⟩⟩
    exact Supplemental.exhausted_iff.mp (bad.exhausted lex parse steps) ⟨_,ready⟩
  · rintro ⟨primary,bad⟩
    refine ⟨primary,?_⟩
    intro _ _ _ _ lex parse steps
    apply Supplemental.exhausted_iff.mpr
    rintro ⟨_,ready⟩
    exact bad ⟨_,.parsed lex parse steps ready⟩

theorem SupplementalFailure.not_primary_failure (bad : SupplementalFailure c goal args source) :
    ¬ ParseFailure c goal args source :=
  fun failed => ParseFailure.iff_no_tree.mp failed bad.primary

theorem ASI.RefinedText.excludes_supplemental (p : ASI.RefinedText c goal args source tree) :
    ¬ SupplementalFailure c goal args source :=
  fun bad => (SupplementalFailure.iff_no_refinement.mp bad).2 ⟨_,p⟩

theorem rejection_iff_no_refined_tree :
    ParseFailure c goal args source ∨ SupplementalFailure c goal args source ↔
      ¬ ∃ tree, ASI.RefinedText c goal args source tree := by
  constructor
  · rintro (bad|bad) ⟨_,p⟩
    · exact p.derivation.excludes_failure bad
    · exact p.excludes_supplemental bad
  · intro bad
    by_cases primary : ∃ tree, TextDerivation c goal args source tree
    · exact .inr (SupplementalFailure.iff_no_refinement.mpr ⟨primary,bad⟩)
    · exact .inl (ParseFailure.iff_no_tree.mpr primary)

namespace Supplemental

private theorem equivalentChildren_eq {nt ts env xs}
    (done : request (.production nt ts env xs) = none) : equivalentChildren nt xs = xs := by
  unfold equivalentChildren
  split
  · contradiction
  · contradiction
  · contradiction
  · rfl

theorem normalize_complete (ready : fullyRefined tree = true) :
    normalizeEquivalentCovers tree = tree := by
  induction tree using childrenInduction with
  | step node ih =>
    have done := (complete_iff node).mp ready
    cases node with
    | terminal | token => rfl
    | production nt ts env xs =>
      have h : xs.map normalizeEquivalentCovers = xs :=
        by simpa using (List.map_congr_left (f := normalizeEquivalentCovers) (g := id)
          (l := xs) (fun x mem => ih _ mem (done.2 _ mem)))
      unfold normalizeEquivalentCovers
      rw [Node.fold,fold_children]
      unfold normalizeEquivalentCovers at h
      rw [h]
      exact congrArg (Node.production nt ts env) (equivalentChildren_eq done.1)

end Supplemental

namespace ASI

private def restoreKids : List Bool → List Node → List Node
  | _, [] => []
  | mask, x :: xs => restoreSpans mask x :: restoreKids (mask.drop x.span.length) xs

private theorem restoreFold (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restoreKids mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restoreKids]
  | cons x xs ih => simp [restoreKids,ih]

private theorem restore_production (nt : NT) (ts : Stream) (env : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts env xs) =
      .production nt (written mask ts) env (restoreKids mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) env) (restoreFold xs mask [])

private theorem symbol_restore (x : Node) (mask : List Bool) :
    (restoreSpans mask x).symbol = x.symbol := by cases x <;> rfl

private theorem terminal_restore (x : Node) (mask : List Bool) (txt : List Nat) :
    Supplemental.terminal (restoreSpans mask x) txt = Supplemental.terminal x txt := by
  cases x <;> rfl

-- Only a bare LeftHandSideExpression → NewExpression → MemberExpression
-- chain can trigger AssignmentPattern. Neither a call nor a member access
-- on a literal is a bare destructuring target.
private theorem member_iff (ts : Stream) (env : Env) (xs : List Node) :
    isDestructuring (.production .MemberExpression ts env xs) = true ↔
    ∃ s e ys, xs = [.production .PrimaryExpression s e ys] ∧ ∃ lit, ys = [lit] ∧
      (lit.symbol == some .ObjectLiteral || lit.symbol == some .ArrayLiteral) = true := by
  constructor
  · unfold isDestructuring
    rw [Node.fold]
    intro h
    split at h <;> simp only [Node.production.injEq, reduceCtorEq, false_and,
      Bool.false_eq_true] at * <;> try contradiction
    rename_i eq
    exact ⟨_,_,_,eq.2.2.2,_,rfl,h⟩
  · rintro ⟨_,_,_,rfl,_,rfl,h⟩
    exact h

private theorem new_iff (ts : Stream) (env : Env) (xs : List Node) :
    isDestructuring (.production .NewExpression ts env xs) = true ↔
    ∃ s e ys, xs = [.production .MemberExpression s e ys] ∧
      isDestructuring (.production .MemberExpression s e ys) = true := by
  constructor
  · unfold isDestructuring
    rw [Node.fold]
    intro h
    split at h <;> simp only [Node.production.injEq, reduceCtorEq, false_and,
      Bool.false_eq_true] at * <;> try contradiction
    rename_i vals eq
    rw [eq.2.2.2] at vals
    rw [Node.foldChildren,Node.foldChildren] at vals
    exact ⟨_,_,_,eq.2.2.2,List.cons.inj vals |>.1.trans h⟩
  · rintro ⟨_,_,_,rfl,h⟩
    exact h

private theorem lhs_iff (ts : Stream) (env : Env) (xs : List Node) :
    isDestructuring (.production .LeftHandSideExpression ts env xs) = true ↔
    ∃ s e ys, xs = [.production .NewExpression s e ys] ∧
      isDestructuring (.production .NewExpression s e ys) = true := by
  constructor
  · unfold isDestructuring
    rw [Node.fold]
    intro h
    split at h <;> simp only [Node.production.injEq, reduceCtorEq, false_and,
      Bool.false_eq_true] at * <;> try contradiction
    rename_i vals eq
    rw [eq.2.2.2] at vals
    rw [Node.foldChildren,Node.foldChildren] at vals
    exact ⟨_,_,_,eq.2.2.2,List.cons.inj vals |>.1.trans h⟩
  · rintro ⟨_,_,_,rfl,h⟩
    exact h

private theorem restore_one_iff (mask : List Bool) (xs : List Node) (nt : NT)
    (P : Stream → Env → List Node → Prop)
    (preserve : ∀ ts env ys, P (written mask ts) env (restoreKids mask ys) ↔ P ts env ys) :
    (∃ ts env ys, restoreKids mask xs = [.production nt ts env ys] ∧ P ts env ys) ↔
    (∃ ts env ys, xs = [.production nt ts env ys] ∧ P ts env ys) := by
  rcases xs with _|⟨x,_|⟨y,ys⟩⟩
  · simp [restoreKids]
  · cases x with
    | terminal | token => simp [restoreKids,restoreSpans,Node.fold]
    | production n ts env ys =>
      simp [restoreKids,restore_production,and_assoc,preserve]
  · simp [restoreKids]

private theorem member_restore (mask : List Bool) (ts : Stream) (env : Env) (xs : List Node) :
    isDestructuring (.production .MemberExpression (written mask ts) env (restoreKids mask xs)) =
      isDestructuring (.production .MemberExpression ts env xs) := by
  apply Bool.eq_iff_iff.mpr
  rw [member_iff,member_iff]
  have h := restore_one_iff mask xs .PrimaryExpression (fun _ _ ys =>
    ∃ lit, ys = [lit] ∧
      (lit.symbol == some .ObjectLiteral || lit.symbol == some .ArrayLiteral) = true) (by
        intro _ _ ys
        rcases ys with _|⟨x,_|⟨y,ys⟩⟩ <;> simp [restoreKids,symbol_restore])
  exact h

private theorem new_restore (mask : List Bool) (ts : Stream) (env : Env) (xs : List Node) :
    isDestructuring (.production .NewExpression (written mask ts) env (restoreKids mask xs)) =
      isDestructuring (.production .NewExpression ts env xs) := by
  apply Bool.eq_iff_iff.mpr
  rw [new_iff,new_iff]
  exact restore_one_iff mask xs .MemberExpression
    (fun s e ys => isDestructuring (.production .MemberExpression s e ys) = true)
    (by intros; rw [member_restore])

private theorem lhs_restore (mask : List Bool) (x : Node)
    (lhs : x.symbol = some .LeftHandSideExpression) :
    isDestructuring (restoreSpans mask x) = isDestructuring x := by
  cases x with
  | terminal => contradiction
  | token => rfl
  | production nt ts env xs =>
    simp only [Node.symbol,Option.some.injEq] at lhs
    subst nt
    apply Bool.eq_iff_iff.mpr
    rw [restore_production,lhs_iff,lhs_iff]
    exact restore_one_iff mask xs .NewExpression
      (fun s e ys => isDestructuring (.production .NewExpression s e ys) = true)
      (by intros; rw [new_restore])

open Supplemental

private theorem lhs_test (mask : List Bool) (x : Node) :
    ((restoreSpans mask x).symbol == some .LeftHandSideExpression &&
      isDestructuring (restoreSpans mask x)) =
    (x.symbol == some .LeftHandSideExpression && isDestructuring x) := by
  by_cases h : x.symbol = some .LeftHandSideExpression
  · rw [symbol_restore,lhs_restore mask x h]
  · rw [symbol_restore,beq_eq_false_iff_ne.mpr h]; rfl

private theorem assignment_restore (mask later : List Bool) (x : Node) (xs : List Node) :
    assignmentContext .AssignmentExpression [] (restoreSpans mask x) (restoreKids later xs) =
      assignmentContext .AssignmentExpression [] x xs := by
  rcases xs with _|⟨op,_|⟨rhs,_|⟨z,zs⟩⟩⟩ <;>
    simp only [restoreKids,assignmentContext,lhs_test] <;> try simp only [symbol_restore,terminal_restore]

private theorem restore_cons (mask : List Bool) (xs : List Node) (x : Node) (rest : List Node) :
    restoreKids mask xs = x :: rest ↔
    ∃ y ys, xs = y :: ys ∧ restoreSpans mask y = x ∧
      restoreKids (mask.drop y.span.length) ys = rest := by
  cases xs <;> simp [restoreKids,and_assoc]

private theorem restore_nil (mask : List Bool) (xs : List Node) :
    restoreKids mask xs = [] ↔ xs = [] := by
  cases xs <;> simp [restoreKids]

-- Dispatch depends on nonterminal names, exact arity and terminal spelling.
-- Virtual punctuation still occurs in the terminal children after restoration.
private theorem request_restore (nt : NT) (ts : Stream) (env : Env)
    (mask : List Bool) (xs : List Node) :
    request (.production nt (written mask ts) env (restoreKids mask xs)) = none ↔
    request (.production nt ts env xs) = none := by
  conv => rhs; unfold request
  split
  all_goals try
    rename_i eq
    rw [Node.production.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl⟩
    simp only [restoreKids, request, assignmentRequest, symbol_restore,
      ite_eq_right_iff, reduceCtorEq, imp_false]
  · rw [assignment_restore]
  all_goals try
    simp only [assignmentContext,forTarget,lhs_test]
    try simp only [symbol_restore,terminal_restore]
  simp only [iff_true]
  apply request.eq_11
  all_goals
    intros
    rename_i h
    rcases Node.production.inj h with ⟨rfl,_,_,eq⟩
    simp only [Node.production.injEq,reduceCtorEq, false_and,forall_const, false_implies] at *
    simp only [restore_cons,restore_nil] at eq
    repeat' rcases eq with ⟨_,_,rfl,_,eq⟩
    try subst_vars
    try simp only [List.cons.injEq,reduceCtorEq,and_false,false_implies] at *
    apply_assumption <;> repeat' first | constructor | rfl

private theorem children_restore (mask : List Bool) (xs : List Node)
    (ih : ∀ x ∈ xs, ∀ m, fullyRefined (restoreSpans m x) = fullyRefined x) :
    (∀ x ∈ restoreKids mask xs, fullyRefined x = true) ↔
      ∀ x ∈ xs, fullyRefined x = true := by
  induction xs generalizing mask with
  | nil => simp [restoreKids]
  | cons x xs rest =>
    simp only [restoreKids,List.forall_mem_cons,ih x List.mem_cons_self,
      rest _ (fun y mem => ih y (List.mem_cons_of_mem x mem))]

/-- ASI only changes the spans of productions. It leaves every
supplemental request active at exactly the same syntactic position. -/
theorem fullyRefined_restore (mask : List Bool) (tree : Node) :
    fullyRefined (restoreSpans mask tree) = fullyRefined tree := by
  induction tree using childrenInduction generalizing mask with
  | step node ih =>
    cases node with
    | terminal | token => rfl
    | production nt ts env xs =>
      apply Bool.eq_iff_iff.mpr
      rw [restore_production,complete_iff,complete_iff,request_restore]
      exact and_congr_right (fun _ => children_restore mask xs ih)

theorem RefinedText.complete (p : RefinedText c goal args source tree) : fullyRefined tree = true := by
  cases p with
  | parsed _ _ _ ref => rw [fullyRefined_restore]; exact ref.complete

theorem RefinedText.ready (p : RefinedText c goal args source tree) : runtimeCoversReady tree = true := by
  rw [runtimeCoversReady_eq]
  rw [normalize_complete p.complete]
  exact p.complete

end ASI

theorem TextDerivation.refinedOfComplete (p : TextDerivation c goal args source tree)
    (done : fullyRefined tree = true) : ASI.RefinedText c goal args source tree := by
  rcases p with ⟨⟨lex,parse,steps,ref⟩⟩
  exact .parsed lex parse steps ⟨ref, by rwa [ASI.fullyRefined_restore] at done⟩

theorem refinedText_iff :
    ASI.RefinedText c goal args source tree ↔
      TextDerivation c goal args source tree ∧ fullyRefined tree = true :=
  ⟨fun h => ⟨h.derivation,h.complete⟩, fun ⟨p,done⟩ => p.refinedOfComplete done⟩

end Ecma262.Grammar
