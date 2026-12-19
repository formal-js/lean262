module

public import Ecma262.CollectionCost.IndexHeight
public import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections Std Std.DTreeMap.Internal

variable {α : Type}

local instance : Ord Value := ⟨cmp⟩

/-- A single tree descent returning both the old entry and an updated
tree. The proofs identify the two results with the corresponding library
operations without performing a second descent in executable code. -/
private structure Edit (q : Value) (f : Option (Bucket α) → Option (Bucket α))
    (t : Tree α) (bal : t.Balanced) where
  read : Nat × Option (Bucket α)
  tree : Impl.SizedBalancedTree Value (fun _ => Bucket α) (t.size-1) (t.size+1)
  saw : read = visit q t
  wrote : tree = Impl.Const.alter q f t bal

private def certify {q : Value} {f : Option (Bucket α) → Option (Bucket α)}
    {t : Tree α} {bal : t.Balanced} (read : Nat × Option (Bucket α)) (tree : Tree α)
    (saw : read = visit q t) (wrote : tree = (Impl.Const.alter q f t bal).impl) :
    Edit q f t bal :=
  ⟨read,⟨tree,by rw [wrote]; exact Impl.SizedBalancedTree.balanced_impl _,
    by rw [wrote]; exact Impl.SizedBalancedTree.lb_le_size_impl _,
    by rw [wrote]; exact Impl.SizedBalancedTree.size_impl_le_ub _⟩,saw,by
      cases wrote; rfl⟩

/-- Rotations and glue are the library’s checked, key-comparison-free tree
operations. Each nonempty search node contributes exactly one key comparison. -/
private def edit (q : Value) (f : Option (Bucket α) → Option (Bucket α))
    (t : Tree α) (bal : t.Balanced) : Edit q f t bal :=
  match t with
  | .leaf =>
    match h : f none with
    | none => certify (0,none) .leaf rfl (by rw [Impl.Const.alter,h])
    | some v => certify (0,none) (.inner 1 q v .leaf .leaf) rfl
        (by rw [Impl.Const.alter,h])
  | .inner sz k v l r =>
    match h : compare q k with
    | .lt =>
      let p := edit q f l bal.left
      certify (p.read.1+1,p.read.2)
        (Impl.balance k v p.tree.impl r p.tree.balanced_impl bal.right
          (bal.at_root.adjust_left p.tree.lb_le_size_impl p.tree.size_impl_le_ub))
        (by change cmp q k = _ at h; rw [visit,h,p.saw])
        (by rw [Impl.Const.alter,h]; simp only [p.wrote])
    | .gt =>
      let p := edit q f r bal.right
      certify (p.read.1+1,p.read.2)
        (Impl.balance k v l p.tree.impl bal.left p.tree.balanced_impl
          (bal.at_root.adjust_right p.tree.lb_le_size_impl p.tree.size_impl_le_ub))
        (by change cmp q k = _ at h; rw [visit,h,p.saw])
        (by rw [Impl.Const.alter,h]; simp only [p.wrote])
    | .eq =>
      match e : f (some v) with
      | none => certify (1,some v) (Impl.glue l r bal.left bal.right bal.at_root)
          (by change cmp q k = _ at h; rw [visit,h])
          (by rw [Impl.Const.alter,h]; simp only [e])
      | some w => certify (1,some v) (.inner sz q w l r)
          (by change cmp q k = _ at h; rw [visit,h])
          (by rw [Impl.Const.alter,h]; simp only [e])

/-- Change a single bucket and return its previous contents and comparison count. -/
def alter (t : Table α) (q : Value) (f : Option (Bucket α) → Option (Bucket α)) :
    (Nat × Option (Bucket α)) × Table α :=
  let p := edit q f t.inner.inner t.inner.wf.balanced
  (p.read,⟨⟨p.tree.impl,by rw [p.wrote]; exact t.inner.wf.constAlter⟩⟩)

theorem alter_read (t : Table α) (q : Value) (f : Option (Bucket α) → Option (Bucket α)) :
    (alter t q f).1 = visit q t.inner.inner := Edit.saw _

theorem alter_table (t : Table α) (q : Value) (f : Option (Bucket α) → Option (Bucket α)) :
    (alter t q f).2 = t.alter q f := by
  let p := edit q f t.inner.inner t.inner.wf.balanced
  have raw : (alter t q f).2.inner.inner = (t.alter q f).inner.inner :=
    congrArg Impl.SizedBalancedTree.impl p.wrote
  generalize (alter t q f).2 = a at *
  generalize t.alter q f = b at *
  rcases a with ⟨⟨a,ha⟩⟩
  rcases b with ⟨⟨b,hb⟩⟩
  change a = b at raw
  subst b
  rfl

end Ecma262.CollectionCost.Index
