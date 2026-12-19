module

public import Ecma262.CollectionCost.OrderedPublic
public import Ecma262.CollectionCost.OrderedHistory

@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections Ecma262.Runtime.ContainerIterators

variable {α : Type}

/-- A round consists of any finite batch of changes between calls to
next. Even after exhaustion, subsequent edits still affect the collection. -/
def changes (s : Ordered α) (edits : List (Edit α)) : Ordered α :=
  edits.foldl edit s

def edited (xs : Entries α) (edits : List (Edit α)) : Entries α :=
  edits.foldl Edit.apply xs

theorem changes_eq (s : Ordered α) (edits : List (Edit α)) :
    (s.changes edits).view = edited s.view edits := by
  induction edits generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    change ((s.edit cmd).changes rest).view = edited (cmd.apply s.view) rest
    rw [ih,edit_eq]

def rounds (s : Ordered α) (cursor : Cursor) :
    List (List (Edit α)) → List (Option (Value × α)) × Cursor × Ordered α
  | [] => ([],cursor,s)
  | edits :: more =>
    let after := s.changes edits
    let (entry,j) := after.next cursor
    let (later,last,final) := rounds after j more
    (entry :: later,last,final)

def listRounds (xs : Entries α) (cursor : Cursor) :
    List (List (Edit α)) → List (Option (Value × α)) × Cursor × Entries α
  | [] => ([],cursor,xs)
  | edits :: more =>
    let after := edited xs edits
    let (entry,j) := Collections.next after cursor
    let (later,last,final) := listRounds after j more
    (entry :: later,last,final)

theorem rounds_eq (s : Ordered α) (cursor : Cursor) (batches : List (List (Edit α))) :
    let r := s.rounds cursor batches
    (r.1,r.2.1,r.2.2.view) = listRounds s.view cursor batches := by
  induction batches generalizing s cursor with
  | nil => rfl
  | cons edits rest ih =>
    simp only [rounds,listRounds,← changes_eq s edits,← next_eq]
    rw [← ih (s.changes edits) ((s.changes edits).next cursor).2]

theorem sticky (s : Ordered α) (batches : List (List (Edit α))) :
    (s.rounds .finished batches).1 = List.replicate batches.length none ∧
      (s.rounds .finished batches).2.1 = .finished := by
  induction batches generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons edits rest ih =>
    obtain ⟨seen,done⟩ := ih (s.changes edits)
    change none :: ((s.changes edits).rounds .finished rest).1 =
      List.replicate (rest.length+1) none ∧ _
    rw [seen,List.replicate_succ]
    exact ⟨rfl,done⟩

/-- After clearing, an insertion uses the original end slot. Any
non-exhausted cursor at or before that position finds it in one comparison,
regardless of how many holes the clear left behind. -/
theorem clear_insert (s : Ordered α) (k : Value) (v : α) (i : Nat) (ok : i ≤ s.index.next) :
    (s.clear.put k v).step (.active i) =
      (1,some (canon k,v),.active (s.index.next+1)) := by
  let t : Tree α := .inner 1 s.index.next (canon k,v) .leaf .leaf
  change ((seek i none t).1,yieldSlot (seek i none t).2) = _
  unfold t
  cases cmp : compare i s.index.next with
  | lt => simp [seek,cmp,yieldSlot]
  | eq => simp [seek,cmp,yieldSlot]
  | gt => exact False.elim (Nat.not_lt_of_ge ok (Nat.compare_eq_gt.mp cmp))

end Ecma262.CollectionCost.Ordered
