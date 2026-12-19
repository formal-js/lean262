module

public import Ecma262.CollectionCost.Repeat
public import Ecma262.CollectionKeys.Sets
public import Ecma262.Runtime.Keyed
public import Ecma262.Runtime.ReferenceRecords.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionKeys
open Collections Ecma262.Runtime

variable {δ : Dispatch} {h mid final : Heap} {v : Value} {obj : ObjectId} {xs : SetData}

theorem normal {p : Program α} {k : α → Program β} {out : β}
    (ok : Runs δ h (Program.bind p k) final (.ok out)) :
    ∃ m x, Runs δ h p m (.ok x) ∧ Runs δ m (k x) final (.ok out) := Runtime.Conventions.bind_ok_split ok

theorem read_entries (ok : Runs δ h (setEntries obj) mid (.ok xs)) :
    mid = h ∧ ∃ c, h.objects obj = some c ∧ c.setData = some xs := by
  unfold setEntries at ok
  obtain ⟨m,c,read,tail⟩ := normal ok
  obtain ⟨d,live,rfl,eq⟩ := EnvironmentRecords.issued read
  cases eq
  cases slot : c.setData with
  | none => rw [slot] at tail; cases tail
  | some entries =>
    rw [slot] at tail; cases tail
    exact ⟨rfl,c,live,slot⟩

namespace Combine

abbrev State := Stage IteratorRecord ⊕ Action IteratorRecord

variable {r : Realm} {other : Value} {record : SetRecord} {state : State}

/-- Only the response to GetIteratorFromMethod may supply a receiver
copy for union or symmetric difference. -/
def obtained (δ : Dispatch) (obj : ObjectId) (other : Value) (record : SetRecord)
    (h : Heap) (it : IteratorRecord) (xs : SetData) : Prop :=
  ∃ m, Runs δ h (getIteratorFromMethod other record.keysMethod) m (.ok it) ∧
    Runs δ m (setEntries obj) m (.ok xs)

def action (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord) :
    Action IteratorRecord → Program (State ⊕ Value)
  | .getIterator next => do
    let it ← getIteratorFromMethod other record.keysMethod
    return .inl (.inl (next it (← setEntries obj)))
  | .has k next => do
    let answer ← call (.object record.hasMethod) other [k]
    return .inl (.inl (next (answer.toBoolean r.options.web)))
  | .stepIterator it next => do
    let v ← it.takeValue r
    return .inl (.inl (next (← setEntries obj) v))
  | .closeIterator it next => do
    it.close r (.ok ())
    return .inl (.inl next)
  | .returnFlag b => return .inr (.boolean b)
  | .createSet ys => do
    let id ← alloc {base := Ordinary.create (some r.setProto), setStorage := some (.load ys)}
    return .inr (.object id)

def body (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord)
    (state : State) : Program (State ⊕ Value) := do
  let current ← setEntries obj
  action r obj other record (match state with
    | .inl stage => advance current stage
    | .inr ready => ready)

theorem code (r : Realm) (obj : ObjectId) (op : SetOp) (other : Value) :
    setCombineList r obj op other = (do
      let record ← interpret (getSetRecord r.options other)
      let xs ← setEntries obj
      Program.repeatFrom (start op xs record.size) (body r obj other record)) := rfl

open CollectionCost

private theorem indexedRead (o : ObjectId) (k : SetData → Program α) :
    Program.bind (setEntries o) k = Program.bind (setIndexData o) (fun s => k s.view) :=
  setIndex_bind o k

private theorem projectedAction (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord)
    (req : Combination.Request IteratorRecord) :
    Program.bind (IndexedCombination.action r obj other record req)
      (Repeat.emit Combination.project) = action r obj other record req.view := by
  cases req <;>
    simp only [IndexedCombination.action,Combination.Request.view,action,indexedRead,
      Bind.bind,Program.bind_assoc,Storage.load_view] <;> try rfl

private theorem projectedBody (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord)
    (s : IndexedCombination.Machine) :
    Program.bind (IndexedCombination.body r obj other record s)
      (Repeat.emit Combination.project) = body r obj other record (Combination.project s) := by
  cases s <;> simp only [IndexedCombination.body,Combination.project,body,indexedRead,
      Bind.bind,Program.bind_assoc,projectedAction,Combination.advance_eq]

private theorem bind_iff (p : Program α) {k l : α → Program β} {out : Outcome β}
    (eq : ∀ y x, Runs δ y (k x) final out ↔ Runs δ y (l x) final out) :
    Runs δ h (Program.bind p k) final out ↔ Runs δ h (Program.bind p l) final out := by
  simp only [Conventions.question_iff,eq]

/-- No assumption about the receiver, keys, iterator or callbacks. The
same heaps and completion occur on the two sides, including failures
during GetSetRecord, acquiring the iterator, a step or an early close. -/
theorem indexed {op : SetOp} {out : Outcome Value} :
    Runs δ h (setCombine r obj op other) final out ↔
      Runs δ h (setCombineList r obj op other) final out := by
  rw [code,setCombine]
  apply bind_iff
  intro mid recd
  rw [setIndex_bind]
  apply bind_iff
  intro start xs
  rw [Repeat.simulate Combination.project _ _ (projectedBody r obj other recd),
    Combination.start_eq]

def output (r : Realm) (h : Heap) (v : Value) : Prop :=
  (∃ b, v = .boolean b) ∨
  ∃ id xs, v = .object id ∧ Valid xs ∧
    h.objects id = some {base := Ordinary.create (some r.setProto), setStorage := some (.load xs)}

def preserved (δ : Dispatch) (r : Realm) (obj : ObjectId) (other : Value)
    (record : SetRecord) (h : Heap) : State ⊕ Value → Prop
  | .inl state => validState (obtained δ obj other record h) state
  | .inr v => output r h v

theorem action_ok {a : Action IteratorRecord} {answer : State ⊕ Value}
    (safe : validAction (obtained δ obj other record h) a)
    (run : Runs δ h (action r obj other record a) final (.ok answer)) :
    preserved δ r obj other record final answer := by
  cases a <;> rw [action] at run
  case getIterator next =>
    obtain ⟨m,it,got,rest⟩ := normal run
    obtain ⟨n,ys,seen,last⟩ := normal rest
    obtain rfl := (read_entries seen).1
    cases last
    exact safe it ys ⟨_,got,seen⟩
  case has =>
    obtain ⟨m,response,_,last⟩ := normal run
    cases last
    exact safe _
  case stepIterator =>
    obtain ⟨m,step,_,rest⟩ := normal run
    obtain ⟨n,ys,_,last⟩ := normal rest
    cases last
    exact safe ys step
  case closeIterator =>
    obtain ⟨_,_,_,last⟩ := normal run
    cases last
    exact safe
  case returnFlag =>
    cases run
    exact Or.inl ⟨_,rfl⟩
  case createSet ys =>
    obtain ⟨m,id,create,last⟩ := normal run
    cases last
    change ReferenceRecords.run _ (alloc _) _ _ _ at create
    rw [ReferenceRecords.run_alloc] at create
    obtain ⟨_,_,rfl,eq⟩ := create
    cases eq
    exact Or.inr ⟨_,ys,rfl,safe,Heap.get_set ..⟩

theorem body_ok {answer : State ⊕ Value}
    (safe : validState (obtained δ obj other record h) state)
    (run : Runs δ h (body r obj other record state) final (.ok answer)) :
    preserved δ r obj other record final answer := by
  rw [body] at run
  obtain ⟨m,current,read,rest⟩ := normal run
  obtain rfl := (read_entries read).1
  apply action_ok _ rest
  cases state with
  | inl stage => exact valid_step safe _ _
  | inr ready => exact safe

theorem loop_ok
    (safe : validState (obtained δ obj other record h) state)
    (run : Runs δ h (Program.repeatFrom state (body r obj other record)) final (.ok v)) :
    output r final v := by
  let invariant := fun (h : Heap) (state : State) (endHeap : Heap) (out : Outcome Value) =>
    validState (obtained δ obj other record h) state →
      ∀ v, out = .ok v → output r endHeap v
  have result : invariant h state final (.ok v) := by
    refine EnvironmentRecords.iterate invariant ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
    · intro _ _ _ _ step ok _ eq; cases eq
      exact body_ok ok step
    · intro _ _ _ _ _ _ _ bad; contradiction
    · intro _ _ _ _ _ _ step rest ok
      exact rest (body_ok ok step)
  exact result safe v rfl

/-- A valid receiver is needed only where its list is copied directly
into the result. Intersection and the three predicate methods impose
no hypothesis. In particular this permits arbitrary repeated yields,
receiver mutations during Has/keys/next, and either size branch. -/
def Copies (δ : Dispatch) (r : Realm) (h : Heap) (obj : ObjectId) (op : SetOp)
    (other : Value) :=
  ∀ m record, Runs δ h (interpret (getSetRecord r.options other)) m (.ok record) →
  ∀ xs, Runs δ m (setEntries obj) m (.ok xs) →
    (op = .difference → Valid xs) ∧
    (op = .union ∨ op = .symmetricDifference →
      ∀ it ys, obtained δ obj other record m it ys → Valid ys)

theorem valid {op : SetOp} (copies : Copies δ r h obj op other)
    (run : Runs δ h (setCombine r obj op other) final (.ok v)) : output r final v := by
  rw [indexed,code] at run
  obtain ⟨m,record,got,rest⟩ := normal run
  obtain ⟨n,xs,read,loop⟩ := normal rest
  have eq := (read_entries read).1
  subst n
  obtain ⟨before,after⟩ := copies _ _ got xs read
  exact loop_ok (valid_start op xs record.size _ before after) loop

theorem no_copy {op : SetOp} (method : op ∈ [SetOp.intersection,.subset,.superset,.disjoint])
    (run : Runs δ h (setCombine r obj op other) final (.ok v)) : output r final v := by
  refine valid ?_ run
  intro m record _ data _
  simp at method
  rcases method with rfl|rfl|rfl|rfl <;> simp

end Combine
end Ecma262.CollectionKeys
