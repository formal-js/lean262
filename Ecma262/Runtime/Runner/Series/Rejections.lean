module

public import Ecma262.Runtime.Runner.Series

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Rejections

abbrev Events := List (ObjectId × Bool)

/-- false records HostPromiseRejectionTracker(reject), true records
HostPromiseRejectionTracker(handle). Distinct promises may interleave. -/
inductive Balanced : List ObjectId → Events → Prop where
  | done : Balanced [] []
  | reject : o ∉ active → Balanced (o :: active) rest →
      Balanced active ((o,false) :: rest)
  | handle : o ∈ active → Balanced (active.erase o) rest →
      Balanced active ((o,true) :: rest)

def check (active : List ObjectId) : Events → Bool
  | [] => active.isEmpty
  | (o,false) :: rest => if o ∈ active then false else check (o :: active) rest
  | (o,true) :: rest => if o ∈ active then check (active.erase o) rest else false

theorem check_iff : check active events = true ↔ Balanced active events := by
  constructor
  · induction events generalizing active with
    | nil =>
      intro ok
      cases active
      · exact .done
      · contradiction
    | cons hd rest ih =>
      obtain ⟨o,_|_⟩ := hd
      · rw [check]
        split
        · intro; contradiction
        · exact fun ok => .reject (by assumption) (ih ok)
      · rw [check]
        split
        · exact fun ok => .handle (by assumption) (ih ok)
        · intro; contradiction
  · intro ok
    induction ok with
    | done => rfl
    | reject fresh _ ih => simpa [check,fresh]
    | handle live _ ih => simpa [check,live]

theorem Balanced.discharge (balanced : Balanced active events) (live : o ∈ active) :
    (o,true) ∈ events := by
  induction balanced with
  | done => contradiction
  | reject _ _ ih => exact .tail _ (ih (.tail _ live))
  | @handle active obj rest _ _ ih =>
    by_cases eq : o = obj
    · subst obj; exact .head _
    · exact .tail _ (ih ((List.mem_erase_of_ne eq).mpr live))

theorem Balanced.later (ok : Balanced active (before ++ (o,false) :: after)) :
    (o,true) ∈ after := by
  induction before generalizing active with
  | nil =>
    cases ok with
    | reject _ rest => exact rest.discharge (.head _)
  | cons x xs ih =>
    cases ok with
    | reject _ rest => exact ih rest
    | handle _ rest => exact ih rest

theorem Balanced.earlier (ok : Balanced active (before ++ (o,true) :: after)) :
    o ∈ active ∨ (o,false) ∈ before := by
  induction before generalizing active with
  | nil =>
    cases ok with
    | handle live _ => exact .inl live
  | cons x xs ih =>
    cases ok with
    | reject _ rest =>
      rcases ih rest with live | previous
      · rcases List.mem_cons.mp live with rfl | older
        · exact .inr (.head _)
        · exact .inl older
      · exact .inr (.tail _ previous)
    | handle _ rest =>
      rcases ih rest with live | previous
      · exact .inl (List.mem_of_mem_erase live)
      · exact .inr (.tail _ previous)

/-- Retain every other conservative queue check. Only matched pairs of
rejection notifications are allowed, with no orphan confirmations. -/
def settled (h : Heap) : Bool :=
  synchronous {h with rejectionEvents := []} && check [] h.rejectionEvents

theorem settled_iff : settled h = true ↔
    synchronous {h with rejectionEvents := []} = true ∧ Balanced [] h.rejectionEvents := by
  rw [settled,Bool.and_eq_true,check_iff]

end Ecma262.Runtime.Runner.Series.Rejections
