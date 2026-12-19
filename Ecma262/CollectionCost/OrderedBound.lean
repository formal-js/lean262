module

public import Ecma262.CollectionCost.OrderedCursor
public import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections Std Std.DTreeMap.Internal

variable {α : Type}

/- A proof-only relabelling to reuse the geometric bound on balanced
search paths. No object is allocated and no relabelling occurs in step. -/
private def shape : Tree α → Index.Tree Unit
  | .leaf => .leaf
  | .inner sz k _ l r =>
    .inner sz (.object ⟨k⟩) ((k,()),[]) (shape l) (shape r)

private theorem shape_size (t : Tree α) : (shape t).size = t.size := by
  cases t <;> rfl

private theorem shape_balanced {t : Tree α} (h : t.Balanced) : (shape t).Balanced := by
  induction h with
  | leaf => exact .leaf
  | inner _ _ root eq ihl ihr =>
    rw [shape]
    exact .inner ihl ihr (by rwa [shape_size,shape_size]) (by rwa [shape_size,shape_size])

private theorem slot_cmp (i j : Nat) :
    Index.cmp (.object ⟨i⟩) (.object ⟨j⟩) = compare i j := by
  change (compare i j).then .eq = compare i j
  cases compare i j <;> rfl

private theorem shape_path (q : Nat) (t : Tree α) (best : Option (Slot α)) :
    (seek q best t).1 = (Index.visit (.object ⟨q⟩) (shape t)).1 := by
  induction t generalizing best with
  | leaf => rfl
  | inner _ k v l r ihl ihr =>
    rw [seek,shape,Index.visit,slot_cmp]
    cases compare q k <;> simp [ihl,ihr]

theorem seek_bound (s : Ordered α) (q : Nat) (best : Option (Slot α)) :
    (seek q best s.positions.inner.inner).1 ≤ Index.ceiling s.live := by
  let j := (seek q best s.positions.inner.inner).1 / 3
  have depth : 3*j ≤ (Index.visit (.object ⟨q⟩) (shape s.positions.inner.inner)).1 := by
    rw [← shape_path _ _ best]
    exact Nat.mul_div_le _ _
  have path := Index.geometric (shape_balanced s.positions.inner.wf.balanced) _ _ depth
  rw [shape_size] at path
  change 4^(3*j) ≤ 3^(3*j) * (s.positions.size+1) at path
  rw [s.size_eq] at path
  have expand : 3^(3*j) * 2^j ≤ 4^(3*j) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have lo : 2^j ≤ s.live+1 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans expand path) (Nat.pow_pos (by decide))
  have hi : j ≤ (s.live+1).log2 := (Nat.le_log2 (by omega)).mpr lo
  unfold Index.ceiling
  omega

theorem step_bound (s : Ordered α) (c : Cursor) :
    (s.step c).1 ≤ Index.ceiling s.live := by
  cases c with
  | finished => exact Nat.zero_le _
  | active i => exact s.seek_bound i none

theorem step_small : ∀ k : Nat, 0 < k → ∃ threshold,
    ∀ (s : Ordered α), threshold ≤ s.live → ∀ c, (s.step c).1 * k < s.live := by
  intro k hk
  obtain ⟨threshold,h⟩ := Index.ceiling_small k hk
  exact ⟨threshold,fun s high c =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (s.step_bound c)) (h _ high)⟩

end Ecma262.CollectionCost.Ordered
