module

public import Ecma262.Runtime.RegExpResultsAudit.Layout

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

abbrev count := countLeftCapturingParensWithin
abbrev marked (node : Node) := (isCapturingGroup node).toNat
def before (xs : List Node) (k : Nat) := ((xs.take k).map count).sum
def start (node : Node) (b k : Nat) := b + marked node + before node.children k
def Inside (node : Node) (b i : Nat) := b ≤ i ∧ i < b + count node

theorem fold_eq (x : Node) (fn : Node → List α → α) :
    x.fold fn = fn x (x.children.map (Node.fold fn)) := Grammar.Node.fold_eq x fn

theorem count_eq (node : Node) : count node = marked node + (node.children.map count).sum := by
  unfold count countLeftCapturingParensWithin
  rw [fold_eq]

private theorem prefix_bound (xs : List Node) (k : Nat) :
    before xs k ≤ (xs.map count).sum := by
  have eq := congrArg (fun ys : List Node => (ys.map count).sum) (List.take_append_drop k xs)
  simp only [List.map_append,List.sum_append] at eq
  unfold before
  omega

private theorem order (xs : List Node) (h : k ≤ l) : before xs k ≤ before xs l := by
  have small := prefix_bound (xs.take l) k
  simpa [before,List.take_take,Nat.min_eq_left h] using small

theorem after_child (idx : node.children[k]? = some child) :
    start node b (k+1) = start node b k + count child := by
  simp [start,before,List.take_add_one,idx,Nat.add_assoc]

theorem Inside.up (idx : node.children[k]? = some child)
    (inside : Inside child (start node b k) i) : Inside node b i := by
  have endBound : start node b (k+1) ≤ b + count node := by
    rw [count_eq,start,Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left (prefix_bound _ _) _) _
  rw [after_child idx] at endBound
  unfold Inside at *
  have ge : b ≤ start node b k := by unfold start;omega
  omega

theorem sibling (idx : node.children[k]? = some child)
    (a : Inside child (start node b k) i) (idy : node.children[l]? = some y)
    (other : Inside y (start node b l) i) : k = l := by
  have one {k l : Nat} {child y : Node} (idx : node.children[k]? = some child)
      (a : Inside child (start node b k) i) (other : Inside y (start node b l) i)
      (less : k < l) : False := by
    have lt : i < start node b (k+1) := (after_child idx).symm ▸ a.2
    exact (Nat.not_le_of_lt lt) (Nat.le_trans (Nat.add_le_add_left (order _ less) _) other.1)
  exact Nat.le_antisymm (Nat.le_of_not_gt (one idy other a)) (Nat.le_of_not_gt (one idx a other))

/-- The two capture offsets are in different alternatives of one
disjunction somewhere in the indicated subtree. The order is left
alternative first, right alternative second. -/
inductive Apart : Node → Nat → Nat → Nat → Prop where
  | fork {node x y : Node} {b i j : Nat} (tag : node.symbol = some .Disjunction) (size : node.children.length = 3)
      (left : node.children[0]? = some x) (right : node.children[2]? = some y)
      (a : Inside x (start node b 0) i) (z : Inside y (start node b 2) j) : Apart node b i j
  | child {node x : Node} {b k i j : Nat} (idx : node.children[k]? = some x) (sep : Apart x (start node b k) i j) :
      Apart node b i j

theorem Apart.inside (apart : Apart node b i j) : Inside node b i ∧ Inside node b j := by
  induction apart with
  | fork _ _ left right a z => exact ⟨a.up left,z.up right⟩
  | child idx _ ih => exact ⟨ih.1.up idx,ih.2.up idx⟩

theorem Apart.down (apart : Apart node b i j) (idx : node.children[k]? = some child)
    (a : Inside child (start node b k) i) (z : Inside child (start node b k) j) :
    Apart child (start node b k) i j := by
  cases apart with
  | fork _ _ left right p q =>
    have := sibling idx a left p
    have := sibling idx z right q
    omega
  | child loc sub =>
    cases sibling idx a loc sub.inside.1
    cases loc.symm.trans idx
    exact sub

theorem Apart.same_side (apart : Apart node b i j) (single : node.symbol ≠ some .Disjunction)
    (idx : node.children[k]? = some child) :
    Inside child (start node b k) i ↔ Inside child (start node b k) j := by
  cases apart with
  | fork tag => contradiction
  | child loc sub =>
    constructor
    · intro p
      cases sibling idx p loc sub.inside.1
      cases loc.symm.trans idx
      exact sub.inside.2
    · intro q
      cases sibling idx q loc sub.inside.2
      cases loc.symm.trans idx
      exact sub.inside.1

theorem Apart.after_mark (apart : Apart node b i j) (mark : isCapturingGroup node = true) :
    i ≠ b ∧ j ≠ b := by
  have more {k i : Nat} {x : Node} (h : Inside x (start node b k) i) : i ≠ b := by
    have lo := h.1
    simp only [start,marked,mark,Bool.toNat_true] at lo
    omega
  cases apart with
  | fork _ _ _ _ a z => exact ⟨more a,more z⟩
  | child _ sub => exact ⟨more sub.inside.1,more sub.inside.2⟩

end Ecma262.Runtime.RegExpParticipation
