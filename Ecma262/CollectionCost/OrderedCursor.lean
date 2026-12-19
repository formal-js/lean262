module

public import Ecma262.CollectionCost.OrderedLayout
public import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections Std Std.DTreeMap.Internal

variable {α : Type}
abbrev Tree (α : Type) := Impl Nat (fun _ => Value × α)
abbrev Slot (α : Type) := Nat × Value × α

/-- Lower-bound search. A left descent saves its parent as the current
best candidate. No probe of a vacant slot occurs, even after a clear. -/
def seek (q : Nat) (best : Option (Slot α)) : Tree α → Nat × Option (Slot α)
  | .leaf => (0,best)
  | .inner _ i e l r =>
    match compare q i with
    | .lt => let step := seek q (some (i,e)) l; (step.1+1,step.2)
    | .eq => (1,some (i,e))
    | .gt => let step := seek q best r; (step.1+1,step.2)

private theorem seek_eq (q : Nat) (best : Option (Slot α)) (t : Tree α) :
    (seek q best t).2 = Impl.Const.getEntryGE?.go q best t := by
  induction t generalizing best with
  | leaf => rfl
  | inner _ i e l r ihl ihr =>
    rw [seek,Impl.Const.getEntryGE?.go]
    cases compare q i <;> first | rfl | exact ihl _ | exact ihr _

theorem seek_list (q : Nat) (p : Positions α) :
    (seek q none p.inner.inner).2 = p.toList.find? (fun e => (compare e.1 q).isGE) := by
  rw [seek_eq]
  change Impl.Const.getEntryGE? q p.inner.inner =
    (Impl.Const.toList p.inner.inner).find? _
  rw [Impl.Const.getEntryGE?_eq_map,Impl.getEntryGE?_eq_find? p.inner.wf.ordered,
    Impl.Const.toList_eq_toListModel_map,List.find?_map]
  rfl

def yieldSlot : Option (Slot α) → Option (Value × α) × Cursor
  | none => (none,.finished)
  | some (i,e) => (some e,.active (i+1))

private theorem ge (x y : Nat) : (compare x y).isGE = decide (y ≤ x) := by
  cases h : compare x y with
  | lt => have := Nat.compare_eq_lt.mp h; simp [Nat.not_le.mpr this]
  | eq => have := Nat.compare_eq_eq.mp h; simp [this]
  | gt => have := Nat.compare_eq_gt.mp h; simp [Nat.le_of_lt this]

private theorem listed_head (xs : Entries α) (offset q : Nat) (h : q ≤ offset) :
    yieldSlot ((listed offset xs).find? (fun e => (compare e.1 q).isGE)) =
      scan offset xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons a ys ih =>
    cases a with
    | none => exact ih (offset+1) (by omega)
    | some e => simp [listed,ge,h,yieldSlot,scan]

theorem listed_scan (xs : Entries α) (offset n : Nat) :
    yieldSlot ((listed offset xs).find? (fun e => (compare e.1 (offset+n)).isGE)) =
      scan (offset+n) (xs.drop n) := by
  induction xs generalizing offset n with
  | nil => simp [listed,yieldSlot,scan]
  | cons a ys ih =>
    cases n with
    | zero => simpa using listed_head (a::ys) offset offset (by omega)
    | succ n =>
      have eq : offset + n.succ = offset+1+n := by omega
      rw [eq,List.drop_succ_cons]
      cases a with
      | none => exact ih (offset+1) n
      | some e =>
        rw [listed,List.find?_cons,ge,decide_eq_false (show ¬offset+1+n ≤ offset by omega)]
        exact ih (offset+1) n

/-- Each call reads the positions of the current collection, not a
snapshot taken when the iterator was opened. A finished cursor is sticky. -/
def step (s : Ordered α) : Cursor → Nat × (Option (Value × α) × Cursor)
  | .finished => (0,none,.finished)
  | .active i =>
    let p := seek i none s.positions.inner.inner
    (p.1,yieldSlot p.2)

def next (s : Ordered α) (cursor : Cursor) := (s.step cursor).2

theorem next_eq (s : Ordered α) (cursor : Cursor) :
    s.next cursor = Collections.next s.view cursor := by
  cases cursor with
  | finished => rfl
  | active i =>
    simp only [next,step,seek_list,s.layout.list,Collections.next]
    simpa only [Nat.zero_add] using listed_scan s.view 0 i

theorem finished (s : Ordered α) : s.step .finished = (0,none,.finished) := rfl

def mapNext (s : Ordered Value) (kind : IterKind) (cursor : Cursor) :
    Option Yield × Cursor :=
  let (e,c) := s.next cursor
  (e.map (fun (k,v) => match kind with
    | .key => .item k | .value => .item v | .pair => .array k v),c)

def setNext (s : Ordered Unit) (pairs : Bool) (cursor : Cursor) :
    Option Yield × Cursor :=
  let (e,c) := s.next cursor
  (e.map (fun (k,_) => if pairs then .array k k else .item k),c)

theorem mapNext_eq (s : Ordered Value) (kind : IterKind) (cursor : Cursor) :
    s.mapNext kind cursor = Collections.mapNext kind s.view cursor := by
  unfold mapNext Collections.mapNext
  rw [next_eq]; cases kind <;> rfl

theorem setNext_eq (s : Ordered Unit) (pairs : Bool) (cursor : Cursor) :
    s.setNext pairs cursor = Collections.setNext pairs s.view cursor := by
  unfold setNext Collections.setNext
  rw [next_eq]

end Ecma262.CollectionCost.Ordered
