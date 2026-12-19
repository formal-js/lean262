module

public import Ecma262.CollectionCost.GroupingProgram
public import Ecma262.CollectionCost.Repeat

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime

variable {α β : Type}

private theorem close_bind (it : IteratorRecord) (r : Realm) (e : Abrupt)
    (k : α → Program β) :
    Program.bind (it.close r (.error e)) k = it.close r (.error e) := by
  unfold IteratorRecord.close IteratorRecord.closeWith
  simp only [Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext out
  cases e <;> cases out with
  | error => rfl
  | ok answer =>
    rcases answer with _|v
    · rfl
    · cases v <;> rfl

private theorem overflow_bind (it : IteratorRecord) (r : Realm) (err : Fault)
    (k : α → Program β) :
    Program.bind (closeWithError r it err) k = closeWithError r it err := by
  simp only [closeWithError,Bind.bind,Program.bind_assoc,close_bind]

private theorem capture_map (p : Program α) (g : α → β) :
    (Program.bind p (fun a => return g a)).capture =
      Program.bind p.capture (fun result => .done (result.map g)) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

/-- Canonicalization is pure. Delaying it until after normal return
does not change any of the error materialization or cleanup effects. -/
private theorem canonical (it : IteratorRecord) (r : Realm) (work : Program Value)
    (k : Value → Program α) :
    Program.bind (it.onAbrupt r (Program.bind work fun x => return canon x)) k =
      Program.bind (it.onAbrupt r work) (fun x => k (canon x)) := by
  simp only [IteratorRecord.onAbrupt,capture_map,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext out
  cases out with
  | ok => rfl
  | error err =>
    cases err <;> simp only [Except.map,Program.done,Program.bind,overflow_bind,close_bind]

def project (s : State) : Nat × Output := (s.1,finish s.2)

theorem commutes (r : Realm) (it : IteratorRecord) (cb : Value) (s : State) :
    Program.bind (step r it cb s) (Repeat.emit project) =
      groupByStep r it cb (fun k => return canon k) (project s) := by
  obtain ⟨i,t⟩ := s
  simp only [step,groupByStep,project]
  by_cases full : i ≥ (2^53-1 : Nat)
  · simp only [full,ite_true,overflow_bind]
  simp only [full,ite_false,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext item
  cases item with
  | none => rfl
  | some v =>
    simp only [Program.bind_assoc,canonical]
    apply congrArg (Program.bind _)
    funext k
    change Program.done (Sum.inl (i+1,finish (accept t k v)) : (Nat × Output) ⊕ Output) = _
    rw [finish_accept]
    rfl

variable {δ : Dispatch} {h f : Heap} {out : Outcome Value} {result : Outcome Output}

theorem loop_iff (r : Realm) (it : IteratorRecord) (cb : Value) :
    Runs δ h (Program.repeatFrom (0,empty) (step r it cb)) f result ↔
      Runs δ h (Program.repeatFrom (0,[])
        (groupByStep r it cb fun k => return canon k)) f result := by
  have sim := Repeat.simulate (δ := δ) (h := h) (f := f) (result := result)
    project (step r it cb) _ (commutes r it cb) (0,empty)
  simpa only [project,finish_empty] using sim

theorem collect_iff (r : Realm) (items cb : Value) :
    Runs δ h (collect r items cb) f result ↔
      Runs δ h (groupBy r items cb (fun k => return canon k)) f result := by
  simp only [collect,groupBy,Bind.bind,Conventions.question_iff]
  apply or_congr _ Iff.rfl
  apply exists_congr; intro m
  apply exists_congr; intro u
  apply and_congr_right; intro _
  apply or_congr _ Iff.rfl
  apply exists_congr; intro m'
  apply exists_congr; intro allowed
  apply and_congr_right; intro _
  cases allowed <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Conventions.question_iff,loop_iff]

def published (r : Realm) (groups : Output) : Program Value := do
  let obj ← construct r.mapConstructor
  for (k,vs) in groups do
    let elements ← createArrayFromList r vs
    writeMap obj ((← mapEntries obj) ++ [some (k,.object elements)])
  return .object obj

/-- Equality of programs, including both reads, the write, constructor and
array effects, even if an abstract dispatch supplies unexpected map data. -/
theorem publish_eq (r : Realm) (groups : Output) : publish r groups = published r groups := by
  simp only [publish,published,mapIndex_bind,appendRecord_eq]
  rfl

theorem indexed_iff (r : Realm) (items cb : Value) :
    Runs δ h (indexed r items cb) f out ↔ Runs δ h (mapGroupBy r items cb) f out := by
  change Runs δ h (Program.bind (collect r items cb) (publish r)) f out ↔
    Runs δ h (Program.bind (groupBy r items cb fun k => return canon k) (published r)) f out
  simp only [Conventions.question_iff,collect_iff,publish_eq]

end Ecma262.CollectionCost.Grouping
