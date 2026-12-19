module

public import Ecma262.Grammar.Chart.Refine.Total.Bound

@[expose] public section

namespace Ecma262.Grammar.Chart.Refinement.Total

abbrev Visit := Node → List Node
abbrev Replace := NT → List Argument → Node → List Node

def Exact (c : Config) (visit : Visit) (x : Node) :=
  ∀ y, y ∈ visit x ↔ FullyRefines c x y

def Below (c : Config) (visit : Visit) (xs : List Node) :=
  ∀ x ∈ xs, Exact c visit x

def Expansion (c : Config) (nt : NT) (args : List Argument) (x y : Node) :=
  ∃ d : Parse c nt args x.span, FullyRefines c (root d) y

def Correct (c : Config) (b : Nat) (reparse : Replace) :=
  ∀ {nt}, Goal nt → ∀ args x, x.span.length < b →
    ∀ y, y ∈ reparse nt args x ↔ Expansion c nt args x y

variable {c : Config} {visit : Visit} {x y : Node} {xs ys : List Node}
  {b : Nat} {reparse : Replace} {nt : NT} {env : Env}

/-- In these contexts leaving the cover at the root of its child would
leave the same request pending, whatever happens farther down. Avoid
enumerating arbitrary refinements of a subtree about to be discarded. -/
def forced : NT → List Node → Bool
  | .PrimaryExpression,[x] | .ArrowParameters,[x] =>
      x.symbol == some .CoverParenthesizedExpressionAndArrowParameterList
  | .CallExpression,[x] | .AsyncArrowFunction,[x,_,_] =>
      x.symbol == some .CoverCallExpressionAndAsyncArrowHead
  | .UnaryExpression,[x] | .AwaitUsingDeclaration,[x,_,_] =>
      x.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | _,_ => false

theorem not_forced (d : RefinesChildren c xs ys)
    (ready : fullyRefined (.production nt ts env ys) = true) : forced nt xs = false := by
  have clear := ((Supplemental.complete_iff _).mp ready).1
  apply Bool.eq_false_iff.mpr
  intro yes
  unfold forced at yes
  split at yes <;> try contradiction
  all_goals
    cases d with
    | cons first rest =>
      cases rest <;> try (simp [Supplemental.request,← first.symbol,yes] at clear; done)
      all_goals
        rename_i _ tail
        cases tail
        rename_i _ tail
        cases tail
        simp [Supplemental.request,← first.symbol,yes] at clear

def Done (ys : List Node) := ∀ y ∈ ys, fullyRefined y = true

theorem done {ts : Stream} (ready : fullyRefined (.production nt ts env ys) = true) :
    Done ys := ((Supplemental.complete_iff _).mp ready).2

theorem done_cons : Done (x::xs) ↔ fullyRefined x = true ∧ Done xs := by
  simp [Done]

/-- Ordinary production refinement is the Cartesian product of all
complete choices for each child. -/
def product (visit : Visit) : List Node → List (List Node)
  | [] => [[]]
  | x::xs =>
    let tail := product visit xs
    (visit x).flatMap fun y => tail.map (y::·)

theorem product_iff (below : Below c visit xs) :
    ys ∈ product visit xs ↔ RefinesChildren c xs ys ∧ Done ys := by
  induction xs generalizing ys with
  | nil =>
    rw [product,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨.nil,by simp [Done]⟩
    · rintro ⟨h,_⟩; cases h; rfl
  | cons x xs ih =>
    have tail : Below c visit xs := fun n m => below n (.tail _ m)
    rw [product]
    simp only [List.mem_flatMap,List.mem_map,below x (.head _) _,ih tail]
    constructor
    · rintro ⟨y,head,zs,⟨rest,ok⟩,rfl⟩
      exact ⟨.cons head.refines rest,done_cons.mpr ⟨head.complete,ok⟩⟩
    · rintro ⟨h,ready⟩
      cases h with
      | cons head rest =>
        obtain ⟨a,b⟩ := done_cons.mp ready
        exact ⟨_,⟨head,a⟩,_,⟨rest,b⟩,rfl⟩

theorem reflexive (c : Config) (xs : List Node) : RefinesChildren c xs xs := RefinesChildren.refl c xs

theorem lhs (used : Supplemental.assignmentContext nt xs x ys = true) :
    x.symbol = some .LeftHandSideExpression := by
  unfold Supplemental.assignmentContext at used
  simp only [Bool.and_eq_true,beq_iff_eq] at used
  exact used.1.1

/-- Enumerate all decompositions admitted by the assignment rule.
The prefix is unchanged, only the suffix is independently refined. -/
def assignments (reparse : Replace) (visit : Visit) (nt : NT) (env : Env)
    (before : List Node) : List Node → List (List Node)
  | [] => []
  | x::xs =>
    (if Supplemental.assignmentContext nt before x xs then
      let tail := product visit xs
      (reparse .AssignmentPattern (arrowArgs env) x).flatMap fun y =>
        tail.map (fun ys => before ++ y :: ys)
    else []) ++ assignments reparse visit nt env (before ++ [x]) xs

theorem assignments_sound (valid : Correct c b reparse)
    (below : Below c visit xs) (small : forestBudget xs ≤ b)
    {before : List Node} {ts : Stream}
    (mem : ys ∈ assignments reparse visit nt env before xs) :
    Refines c (.production nt ts env (before ++ xs)) (.production nt ts env ys) := by
  induction xs generalizing before with
  | nil => simp [assignments] at mem
  | cons x xs ih =>
    have tail : Below c visit xs := fun n m => below n (.tail _ m)
    rw [forestBudget,Nat.max_le] at small
    rw [assignments,List.mem_append] at mem
    rcases mem with now|later
    · split at now
      next used =>
        have h := Nat.lt_of_lt_of_le (cover_budget (lhs used) rfl) small.1
        simp only [List.mem_flatMap,List.mem_map,valid .pattern _ x h,product_iff tail] at now
        obtain ⟨y,⟨d,repl⟩,out,rest,rfl⟩ := now
        exact .assignment x (lhs used) used d repl.refines rest.1
      · contradiction
    · simpa only [List.append_assoc,List.singleton_append] using ih tail small.2 later

theorem assignments_complete (valid : Correct c b reparse)
    {front middle after out : List Node}
    (below : Below c visit (middle ++ x :: after))
    (small : forestBudget (middle ++ x :: after) ≤ b)
    (used : Supplemental.assignmentContext nt (front ++ middle) x after = true)
    (d : Parse c .AssignmentPattern (arrowArgs env) x.span) (sub : FullyRefines c (root d) y)
    (rest : RefinesChildren c after out ∧ Done out) :
    (front ++ middle) ++ y :: out ∈
      assignments reparse visit nt env front (middle ++ x :: after) := by
  induction middle generalizing front with
  | nil =>
    simp only [List.nil_append,List.append_nil] at below small used ⊢
    rw [forestBudget,Nat.max_le] at small
    have tail : Below c visit after := fun n m => below n (.tail _ m)
    have h := Nat.lt_of_lt_of_le (cover_budget (lhs used) rfl) small.1
    rw [assignments,List.mem_append,ite_eq_left used]
    exact .inl (List.mem_flatMap.mpr ⟨y,(valid .pattern _ x h y).mpr ⟨d,sub⟩,
      List.mem_map.mpr ⟨_,(product_iff tail).mpr rest,rfl⟩⟩)
  | cons a more ih =>
    simp only [List.cons_append] at below small ⊢
    rw [forestBudget,Nat.max_le] at small
    rw [assignments,List.mem_append]
    right
    have next := ih (front := front ++ [a]) (fun n m => below n (.tail _ m)) small.2
      (by simpa only [List.append_assoc,List.singleton_append] using used)
    simpa only [List.append_assoc,List.singleton_append] using next

/-- Four one-child rules and the two three-child special rules.
The await-using replacement specifically keeps its parse root intact. -/
def specials (c : Config) (fast : Nat) (reparse : Replace) (visit : Visit)
    (nt : NT) (env : Env) (xs : List Node) : List (List Node) :=
  match nt,xs with
  | .PrimaryExpression,[x] =>
    if x.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      (reparse .ParenthesizedExpression (arrowArgs env) x).map (fun y => [y])
    else []
  | .ArrowParameters,[x] =>
    if x.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      (reparse .ArrowFormalParameters (arrowArgs env) x).map (fun y => [y])
    else []
  | .CallExpression,[x] =>
    if x.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      (reparse .CallMemberExpression (arrowArgs env) x).map (fun y => [y])
    else []
  | .UnaryExpression,[x] =>
    if x.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      (reparse .AwaitExpression [if env .Yield then .on .Yield else .off .Yield] x).map
        (fun y => [y])
    else []
  | .AsyncArrowFunction,[x,arrow,body] =>
    if x.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      if validAsyncCover x then
        let tail := visit body
        (reparse .AsyncArrowHead [] x).flatMap fun y => tail.map fun z => [y,arrow,z]
      else []
    else []
  | .AwaitUsingDeclaration,[x,bindings,semi] =>
    if x.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      let tail := visit bindings
      (totalParses c .AwaitUsingDeclarationHead [] x.span fast).val.flatMap fun p =>
        tail.map fun z => [root p,z,semi]
    else []
  | _,_ => []

theorem specials_sound (valid : Correct c b reparse)
    (below : Below c visit xs) (small : forestBudget xs ≤ b)
    {fast : Nat} {ts : Stream}
    (mem : ys ∈ specials c fast reparse visit nt env xs) :
    Refines c (.production nt ts env xs) (.production nt ts env ys) := by
  unfold specials at mem
  split at mem <;> try contradiction
  all_goals
    split at mem <;> try contradiction
    rename_i sym
    rw [beq_iff_eq] at sym
    rw [forestBudget,Nat.max_le] at small
    have h := Nat.lt_of_lt_of_le (cover_budget sym rfl) small.1
  · obtain ⟨y,ok,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,sub⟩ := (valid .parens _ _ h _).mp ok
    exact .grouping _ sym d sub.refines
  · obtain ⟨y,ok,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,sub⟩ := (valid .arrow _ _ h _).mp ok
    exact .arrow _ sym d sub.refines
  · obtain ⟨y,ok,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,sub⟩ := (valid .call _ _ h _).mp ok
    exact .callMember _ sym d sub.refines
  · obtain ⟨y,ok,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,sub⟩ := (valid .awaited _ _ h _).mp ok
    exact .awaitExpression _ sym d sub.refines
  · split at mem <;> try contradiction
    rename_i checked
    simp only [List.mem_flatMap,List.mem_map] at mem
    obtain ⟨y,ok,z,tail,rfl⟩ := mem
    obtain ⟨d,sub⟩ := (valid .asyncArrow _ _ h _).mp ok
    exact .asyncArrow _ sym checked d sub.refines ((below _ (.tail _ (.tail _ (.head _))) _).mp tail).refines
  · simp only [List.mem_flatMap,List.mem_map] at mem
    obtain ⟨d,_,z,tail,rfl⟩ := mem
    exact .awaitUsing _ sym d ((below _ (.tail _ (.head _)) _).mp tail).refines

def choices (c : Config) (fast : Nat) (reparse : Replace) (visit : Visit)
    (nt : NT) (env : Env) (xs : List Node) : List (List Node) :=
  (if forced nt xs then [] else product visit xs) ++ specials c fast reparse visit nt env xs ++
    assignments reparse visit nt env [] xs

theorem ordinary {ts : Stream} (below : Below c visit xs) (d : RefinesChildren c xs ys)
    (ready : fullyRefined (.production nt ts env ys) = true) :
    ys ∈ (if forced nt xs then [] else product visit xs) := by
  rw [not_forced d ready]
  exact (product_iff below).mpr ⟨d,done ready⟩

theorem choices_iff (valid : Correct c b reparse)
    (below : Below c visit xs) (small : forestBudget xs ≤ b)
    {fast : Nat} {ts : Stream} {tree : Node} (ready : fullyRefined tree = true) :
    tree ∈ (choices c fast reparse visit nt env xs).map (Node.production nt ts env) ↔
      Refines c (.production nt ts env xs) tree := by
  simp only [List.mem_map,choices,List.mem_append]
  constructor
  · rintro ⟨out,choice,rfl⟩
    rcases choice with (ordinary|special)|assignment
    · split at ordinary <;> try contradiction
      exact .production ((product_iff below).mp ordinary).1
    · exact specials_sound valid below small special
    · exact assignments_sound valid below small (before := []) assignment
  · intro h
    cases h with
    | unchanged => exact ⟨_,.inl (.inl (ordinary below (reflexive _ _) ready)),rfl⟩
    | production d => exact ⟨_,.inl (.inl (ordinary below d ready)),rfl⟩
    | assignment x _ used d sub rest =>
      have complete := done ready
      refine ⟨_,.inr (assignments_complete valid (front := []) below small used d ⟨sub,?_⟩ ⟨rest,?_⟩),rfl⟩
      · exact complete _ (List.mem_append_right _ (.head _))
      · exact fun _ hm => complete _ (List.mem_append_right _ (.tail _ hm))
    | grouping x sym d sub =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      have size := Nat.lt_of_lt_of_le (cover_budget sym rfl)
        (Nat.le_trans (budget_le (.head _)) small)
      simp only [specials,sym,beq_self_eq_true,↓reduceIte]
      exact List.mem_map.mpr ⟨_,(valid .parens _ _ size _).mpr ⟨d,sub,done ready _ (.head _)⟩,rfl⟩
    | arrow x sym d sub =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      have size := Nat.lt_of_lt_of_le (cover_budget sym rfl)
        (Nat.le_trans (budget_le (.head _)) small)
      simp only [specials,sym,beq_self_eq_true,↓reduceIte]
      exact List.mem_map.mpr ⟨_,(valid .arrow _ _ size _).mpr ⟨d,sub,done ready _ (.head _)⟩,rfl⟩
    | callMember x sym d sub =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      have size := Nat.lt_of_lt_of_le (cover_budget sym rfl)
        (Nat.le_trans (budget_le (.head _)) small)
      simp only [specials,sym,beq_self_eq_true,↓reduceIte]
      exact List.mem_map.mpr ⟨_,(valid .call _ _ size _).mpr ⟨d,sub,done ready _ (.head _)⟩,rfl⟩
    | awaitExpression x sym d sub =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      have size := Nat.lt_of_lt_of_le (cover_budget sym rfl)
        (Nat.le_trans (budget_le (.head _)) small)
      simp only [specials,sym,beq_self_eq_true,↓reduceIte]
      exact List.mem_map.mpr ⟨_,(valid .awaited _ _ size _).mpr ⟨d,sub,done ready _ (.head _)⟩,rfl⟩
    | asyncArrow x sym checked d sub bodySub =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      have size := Nat.lt_of_lt_of_le (cover_budget sym rfl)
        (Nat.le_trans (budget_le (.head _)) small)
      simp only [specials,sym,beq_self_eq_true,checked,↓reduceIte]
      exact List.mem_flatMap.mpr ⟨_,(valid .asyncArrow _ _ size _).mpr ⟨d,sub,done ready _ (.head _)⟩,
        List.mem_map.mpr ⟨_,(below _ (.tail _ (.tail _ (.head _))) _).mpr
          ⟨bodySub,done ready _ (.tail _ (.tail _ (.head _)))⟩,rfl⟩⟩
    | awaitUsing x sym d rest =>
      refine ⟨_,.inl (.inr ?_),rfl⟩
      simp only [specials,sym,beq_self_eq_true,↓reduceIte]
      exact List.mem_flatMap.mpr ⟨d,(totalParses c _ _ _ fast).property d,
        List.mem_map.mpr ⟨_,(below _ (.tail _ (.head _)) _).mpr
          ⟨rest,done ready _ (.tail _ (.head _))⟩,rfl⟩⟩

end Ecma262.Grammar.Chart.Refinement.Total
