module

public import Ecma262.CollectionCost.StorageOps

@[expose] public section

namespace Ecma262.CollectionCost.Combination
open Collections

abbrev Slots := Storage Unit

/-- Stored sets are persistent. A saved copy and the live receiver may
therefore diverge across calls to user code. Keep both operands in the
continuation even when the callback deletes and reinserts its argument. -/
inductive Step (ι : Type) where
  | walk (op : Walk) (i : Cursor) (result : Slots)
  | iterate (it : ι) (op : Keys) (result : Slots)
  | closeFalse (it : ι)
  | flag (b : Bool)
  | newSet (data : Slots)

inductive Request (ι : Type) where
  | getIterator (after : ι → Slots → Step ι)
  | has (key : Value) (after : Bool → Step ι)
  | stepIterator (it : ι) (after : Slots → Option Value → Step ι)
  | closeIterator (it : ι) (after : Step ι)
  | returnFlag (v : Bool)
  | createSet (xs : Slots)

def start (op : SetOp) (xs : Slots) (other : Cardinality) : Step ι ⊕ Request ι :=
  let small := other.ge (xs.live)
  match op with
  | .difference => if small then .inl (.walk .difference (.active 0) xs)
                   else .inr (.getIterator (fun it _ => .iterate it .difference xs))
  | .intersection => if small then .inl (.walk .intersection (.active 0) (.load []))
                     else .inr (.getIterator (fun it _ => .iterate it .intersection (.load [])))
  | .disjoint => if small then .inl (.walk .disjoint (.active 0) (.load []))
                 else .inr (.getIterator (fun it _ => .iterate it .disjoint (.load [])))
  | .subset => .inl (if small then .walk .subset (.active 0) (.load []) else .flag false)
  | .superset => if other.le (xs.live) then .inr (.getIterator (fun it _ => .iterate it .superset (.load [])))
                 else .inl (.flag false)
  | .union => .inr (.getIterator (fun it => .iterate it .union))
  | .symmetricDifference => .inr (.getIterator (fun it => .iterate it .symmetricDifference))

def afterKey (it : ι) (op : Keys) (out current : Slots) (v : Option Value) : Step ι :=
  match v with
  | none => match op with
    | .disjoint | .superset => .flag true
    | _ => .newSet out
  | some k =>
    let present := current.has k
    match op with
    | .union => .iterate it op (out.put k ())
    | .difference => .iterate it op (out.remove k).2
    | .intersection => .iterate it op (if present then out.put k () else out)
    | .symmetricDifference => .iterate it op (if present then (out.remove k).2 else out.put k ())
    | .disjoint => if present then .closeFalse it else .iterate it op out
    | .superset => if present then .iterate it op out else .closeFalse it

def advance (current : Slots) : Step ι → Request ι
  | .flag b => .returnFlag b
  | .newSet result => .createSet result
  | .closeFalse it => .closeIterator it (.flag false)
  | .iterate it op out => .stepIterator it (afterKey it op out)
  | .walk op i out =>
    let source := match op with | .difference => out | _ => current
    match source.next i with
    | (none,_) => match op with
      | .difference | .intersection => .createSet out
      | .disjoint | .subset => .returnFlag true
    | (some (k,_),j) => .has k fun yes =>
      match op with
      | .difference => .walk op j (if yes then (out.remove k).2 else out)
      | .intersection => .walk op j (if yes then out.put k () else out)
      | .disjoint => if yes then .flag false else .walk op j out
      | .subset => if yes then .walk op j out else .flag false


variable {ι : Type}

def Step.view : Step ι → Stage ι
  | .walk op i xs => .walk op i xs.view
  | .iterate it op xs => .iterate it op xs.view
  | .closeFalse it => .closeFalse it
  | .flag b => .flag b
  | .newSet xs => .newSet xs.view

def Request.view : Request ι → Action ι
  | .getIterator k => .getIterator (fun it xs => (k it (.load xs)).view)
  | .has key k => .has key (fun yes => (k yes).view)
  | .stepIterator it k => .stepIterator it (fun xs v => (k (.load xs) v).view)
  | .closeIterator it next => .closeIterator it next.view
  | .returnFlag b => .returnFlag b
  | .createSet xs => .createSet xs.view

abbrev State (ι : Type) := Step ι ⊕ Request ι
abbrev Original (ι : Type) := Stage ι ⊕ Action ι

def project : State ι → Original ι
  | .inl step => .inl step.view
  | .inr req => .inr req.view

theorem start_eq (op : SetOp) (xs : Slots) (size : Cardinality) :
    project (ι := ι) (start op xs size) = Collections.start op xs.view size := by
  cases op <;> simp only [start,Collections.start,Storage.live_eq] <;>
    try split
  all_goals rfl

theorem afterKey_eq (it : ι) (op : Keys) (out current : Slots) (v : Option Value) :
    (afterKey it op out current v).view =
      Collections.afterKey it op out.view current.view v := by
  cases v <;> cases op <;>
    simp only [afterKey,Collections.afterKey,Storage.has_eq,CollectionKeys.set_has,
      Storage.remove_eq,Storage.put_eq,CollectionKeys.set_add] <;> try split
  all_goals rfl

theorem advance_eq (current : Slots) (step : Step ι) :
    (advance current step).view = Collections.advance current.view step.view := by
  cases step with
  | iterate it op out =>
    rw [advance,Step.view,Collections.advance,Request.view]
    exact congrArg (Action.stepIterator it) (funext fun xs => funext fun v =>
      afterKey_eq it op out (.load xs) v)
  | walk op i out =>
    cases op <;>
      simp only [advance,Step.view,Collections.advance,Storage.next_eq] <;> split <;> rename_i h <;> rw [h]
    all_goals try rfl
    all_goals
      simp only [Request.view]
      apply congrArg (Action.has _)
      funext yes
      cases yes <;> simp only [Bool.false_eq_true,ite_true,ite_false,Storage.put_eq,
        Storage.remove_eq,CollectionKeys.set_add] <;> rfl
  | _ => rfl

end Ecma262.CollectionCost.Combination
