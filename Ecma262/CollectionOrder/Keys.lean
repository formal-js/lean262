module

public import Ecma262.CollectionKeys.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys

private theorem all (l : List Value) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

/-- Keep the receiver’s order and append only first occurrences of new keys. -/
def extend (base incoming : List Value) :=
  base ++ (incoming.filter fun x => !base.contains x).eraseDups

@[simp] theorem extend_nil (base : List Value) : extend base [] = base := by
  simp [extend]

@[simp] theorem extend_empty (incoming : List Value) : extend [] incoming = incoming.eraseDups := by
  simp [extend,all]

theorem extend_cons (base : List Value) (k : Value) (tail : List Value) :
    extend base (k :: tail) = extend (if k ∈ base then base else base ++ [k]) tail := by
  by_cases ok : k ∈ base
  · simp [extend,ok]
  simp [extend,ok,Bool.beq_eq_decide_eq,List.eraseDups_cons,List.filter_filter,
    Bool.and_comm]

theorem extend_step (xs : SetData) (k : Value) (tail : List Value) :
    extend (keys xs) (canon k :: tail) = extend (keys (setAdd xs k)) tail := by
  simp only [set_add,keys_put,has_iff,extend_cons]

abbrev Events := List (Value × SetData)
def incoming (events : Events) := events.map fun e => canon e.1
def accepted (events : Events) := events.filterMap fun e =>
  if setHas e.2 e.1 then some (canon e.1) else none

variable {it : ι} {xs ys : SetData} {events : Events}

theorem intersection_keys (history : Yields it .intersection xs events ys) :
    keys ys = extend (keys xs) (accepted events) := by
  induction history with
  | nil => exact (extend_nil _).symm
  | @more data current k acc trace out hit later ih =>
    cases seen : setHas current k <;> simp [afterKey,seen] at hit <;>
      subst acc <;> simp [ih,accepted,seen,extend_step]

theorem union_keys (history : Yields it .union xs events ys) :
    keys ys = extend (keys xs) (incoming events) := by
  induction history with
  | nil => exact (extend_nil _).symm
  | @more data current k acc trace out hit later ih =>
    simp [afterKey] at hit
    subst acc
    simp [ih,incoming,extend_step]

theorem difference_keys (history : Yields it .difference xs events ys) (ok : Valid xs) :
    keys ys = (keys xs).filter fun k => !(incoming events).contains k := by
  induction history with
  | nil => simp [incoming,all]
  | @more data current k acc trace out hit later ih =>
    simp [afterKey] at hit
    subst acc
    rw [ih (ok.delete_key k),(delete_result _ _).2,ok.unique.erase_eq_filter]
    simp [incoming,List.filter_filter,Bool.and_comm,bne,Bool.beq_eq_decide_eq]

/-- A repeat yield can erase a key which it inserted earlier, or append at
a new position. Presence refers to the live receiver after this yield. -/
def symmetric (base : List Value) (events : Events) : List Value :=
  events.foldl (fun acc e => if setHas e.2 e.1 then acc.erase (canon e.1)
      else extend acc [canon e.1]) base

theorem symmetric_keys (history : Yields it .symmetricDifference xs events ys) :
    keys ys = symmetric (keys xs) events := by
  induction history with
  | nil => rfl
  | @more data current k acc trace out hit later ih =>
    cases seen : setHas current k <;> simp [afterKey,seen] at hit <;>
      subst acc <;> simp [ih,symmetric,seen,extend_step,(delete_result _ _).2]

end Ecma262.CollectionOrder
