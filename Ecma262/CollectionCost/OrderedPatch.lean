module

public import Ecma262.CollectionCost.OrderedBound
public import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections Std Std.DTreeMap.Internal

variable {α : Type}

/-- Specialize the library's balanced alter to a fixed replacement
(possibly a hole), counting each comparison with a slot number. -/
private structure Patch (i : Nat) (value : Option (Value × α))
    (t : Tree α) (b : t.Balanced) where
  comparisons : Nat
  result : Impl.SizedBalancedTree Nat (fun _ => Value × α) (t.size-1) (t.size+1)
  path : ∀ best, comparisons = (seek i best t).1
  rebuilt : result = Impl.Const.alter i (fun _ => value) t b

private def certified {i : Nat} {v : Option (Value × α)} {t : Tree α} {b : t.Balanced}
    (cost : Nat) (u : Tree α) (path : ∀ best, cost = (seek i best t).1)
    (built : u = (Impl.Const.alter i (fun _ => v) t b).impl) : Patch i v t b :=
  ⟨cost,⟨u,by rw [built]; exact Impl.SizedBalancedTree.balanced_impl _,
    by rw [built]; exact Impl.SizedBalancedTree.lb_le_size_impl _,
    by rw [built]; exact Impl.SizedBalancedTree.size_impl_le_ub _⟩,path,by cases built; rfl⟩

private def descend (i : Nat) (v : Option (Value × α)) (t : Tree α) (b : t.Balanced) :
    Patch i v t b :=
  match t with
  | .leaf =>
    match v with
    | none => certified 0 .leaf (fun _ => rfl) rfl
    | some x => certified 0 (.inner 1 i x .leaf .leaf) (fun _ => rfl) rfl
  | .inner sz j e l r =>
    match h : compare i j with
    | .lt =>
      let p := descend i v l b.left
      certified (p.comparisons+1)
        (Impl.balance j e p.result.impl r p.result.balanced_impl b.right
          (b.at_root.adjust_left p.result.lb_le_size_impl p.result.size_impl_le_ub))
        (by intro best; rw [seek,h,p.path (some (j,e))])
        (by rw [Impl.Const.alter,h]; simp only [p.rebuilt])
    | .gt =>
      let p := descend i v r b.right
      certified (p.comparisons+1)
        (Impl.balance j e l p.result.impl b.left p.result.balanced_impl
          (b.at_root.adjust_right p.result.lb_le_size_impl p.result.size_impl_le_ub))
        (by intro best; rw [seek,h,p.path best])
        (by rw [Impl.Const.alter,h]; simp only [p.rebuilt])
    | .eq =>
      match v with
      | none => certified 1 (Impl.glue l r b.left b.right b.at_root)
          (by intro; rw [seek,h]) (by rw [Impl.Const.alter,h])
      | some x => certified 1 (.inner sz i x l r)
          (by intro; rw [seek,h]) (by rw [Impl.Const.alter,h])

def patch (p : Positions α) (i : Nat) (v : Option (Value × α)) : Nat × Positions α :=
  let d := descend i v p.inner.inner p.inner.wf.balanced
  (d.comparisons,⟨⟨d.result.impl,by rw [d.rebuilt]; exact p.inner.wf.constAlter⟩⟩)

theorem patch_bound (s : Ordered α) (i : Nat) (v : Option (Value × α)) :
    (patch s.positions i v).1 ≤ Index.ceiling s.live := by
  let d := descend i v s.positions.inner.inner s.positions.inner.wf.balanced
  exact Nat.le_trans (Nat.le_of_eq (d.path none)) (s.seek_bound i none)

theorem patch_eq (p : Positions α) (i : Nat) (v : Option (Value × α)) :
    (patch p i v).2 = p.alter i (fun _ => v) := by
  let d := descend i v p.inner.inner p.inner.wf.balanced
  have e : (patch p i v).2.inner.inner = (p.alter i (fun _ => v)).inner.inner :=
    congrArg Impl.SizedBalancedTree.impl d.rebuilt
  generalize (patch p i v).2 = a at *
  generalize p.alter i (fun _ => v) = b at *
  rcases a with ⟨⟨a,ha⟩⟩
  rcases b with ⟨⟨b,hb⟩⟩
  change a = b at e
  subst b
  rfl

variable {p : Positions α} {xs : Entries α} {i : Nat}

theorem Layout.patch_at (ok : Layout p xs) (lt : i < xs.length) (v : Option (Value × α)) :
    Layout (patch p i v).2 (xs.set i v) := by
  intro j
  simp only [patch_eq,TreeMap.getElem?_alter,List.getElem?_set,Nat.compare_eq_eq,ok j]
  by_cases same : i = j
  · subst j; simp [lt]
  · simp [same]

theorem Layout.append (ok : Layout p xs) (v : Value × α) :
    Layout (patch p xs.length (some v)).2 (xs ++ [some v]) := by
  intro j
  simp only [patch_eq,TreeMap.getElem?_alter,List.getElem?_append,Nat.compare_eq_eq,ok j]
  by_cases lt : j < xs.length
  · simp [lt,Nat.ne_of_gt lt]
  by_cases same : xs.length = j
  · subst j; simp
  have off : [some v][j-xs.length]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
  simp [lt,same,off]

end Ecma262.CollectionCost.Ordered
