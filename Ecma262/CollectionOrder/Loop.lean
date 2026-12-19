module

public import Ecma262.CollectionKeys.Combine

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime CollectionKeys.Combine

structure Context where
  δ : Dispatch
  r : Realm
  obj : ObjectId
  other : Value
  record : SetRecord

def Seen (p : Context) (h : Heap) (xs : SetData) :=
  Runs p.δ h (setEntries p.obj) h (.ok xs)

def Created (p : Context) (h f : Heap) (v : Value) (xs : SetData) :=
  ∃ id, h.objects id = none ∧
    f = h.set id {base := Ordinary.create (some p.r.setProto), setStorage := some (.load xs)} ∧
    v = .object id

def Get (p : Context) (h m : Heap) (it : IteratorRecord) (copy : SetData) :=
  Runs p.δ h (getIteratorFromMethod p.other p.record.keysMethod) m (.ok it) ∧
  Seen p m copy

def Asked (p : Context) (h m : Heap) (k : Value) (yes : Bool) :=
  ∃ answer, Runs p.δ h (call (.object p.record.hasMethod) p.other [k]) m (.ok answer) ∧
    yes = answer.toBoolean p.r.options.web

def Follow (p : Context) (h : Heap) (rest : Heap → State → Prop) (f : Heap) (v : Value) :
    Action IteratorRecord → Prop
  | .getIterator k => ∃ m it after, Get p h m it after ∧ rest m (.inl (k it after))
  | .stepIterator it k => ∃ m step after,
      Runs p.δ h (it.takeValue p.r) m (.ok step) ∧ Seen p m after ∧ rest m (.inl (k after step))
  | .has key k => ∃ m yes, Asked p h m key yes ∧ rest m (.inl (k yes))
  | .closeIterator it stage => ∃ m, Runs p.δ h (it.close p.r (.ok ())) m (.ok ()) ∧
      rest m (.inl stage)
  | .returnFlag b => h = f ∧ v = .boolean b
  | .createSet ys => Created p h f v ys

/-- The index counts loop transitions in an actual finite execution. There
is no bound on this number or on what code is run inside each callback. -/
def Chain (p : Context) (f : Heap) (v : Value) : Nat → Heap → State → Prop
  | 0,_,_ => False
  | n+1,h,state => ∃ current, Seen p h current ∧
      Follow p h (Chain p f v n) f v (match state with
        | .inl stage => advance current stage
        | .inr a => a)

variable {p : Context} {h m f : Heap} {v : Value} {state : State}

private theorem inspect {a : Action IteratorRecord} {answer : State ⊕ Value}
    {rest : Heap → State → Prop}
    (run : Runs p.δ h (action p.r p.obj p.other p.record a) m (.ok answer))
    (post : match answer with
      | .inr value => f = m ∧ v = value
      | .inl st => rest m st) :
    Follow p h rest f v a := by
  cases a <;> rw [action] at run
  case getIterator =>
    obtain ⟨_,it,got,tail⟩ := normal run
    obtain ⟨_,seen,read,last⟩ := normal tail
    obtain rfl := (read_entries read).1
    cases last
    exact ⟨_,_,_,⟨got,read⟩,post⟩
  case has =>
    obtain ⟨_,_,ask,last⟩ := normal run
    cases last
    exact ⟨_,_,⟨_,ask,rfl⟩,post⟩
  case stepIterator =>
    obtain ⟨_,_,got,tail⟩ := normal run
    obtain ⟨_,_,read,last⟩ := normal tail
    obtain rfl := (read_entries read).1
    cases last
    exact ⟨_,_,_,got,read,post⟩
  case closeIterator =>
    obtain ⟨_,_,close,last⟩ := normal run
    cases last
    exact ⟨_,close,post⟩
  case returnFlag =>
    cases run
    exact ⟨post.1.symm,post.2⟩
  case createSet =>
    obtain ⟨_,_,create,last⟩ := normal run
    cases last
    change ReferenceRecords.run _ (alloc _) _ _ _ at create
    rw [ReferenceRecords.run_alloc] at create
    obtain ⟨_,free,rfl,eq⟩ := create
    cases eq
    exact ⟨_,free,post.1,post.2⟩

private theorem inspect_body {answer : State ⊕ Value} {n : Nat}
    (run : Runs p.δ h (body p.r p.obj p.other p.record state) m (.ok answer))
    (post : match answer with
      | .inr value => f = m ∧ v = value
      | .inl st => Chain p f v n m st) :
    Chain p f v (n+1) h state := by
  rw [body] at run
  obtain ⟨_,_,read,act⟩ := normal run
  obtain rfl := (read_entries read).1
  cases answer <;> exact ⟨_,read,inspect act post⟩

theorem chain (run : Runs p.δ h
    (Program.repeatFrom state (body p.r p.obj p.other p.record)) f (.ok v)) :
    ∃ n, Chain p f v n h state := by
  let motive := fun (x : Heap) (s : State) (y : Heap) (out : Outcome Value) =>
    ∀ w, out = .ok w → ∃ n, Chain p y w n x s
  have result : motive h state f (.ok v) := by
    refine EnvironmentRecords.iterate motive ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
    · intro _ _ _ _ step _ eq; cases eq
      exact ⟨1,inspect_body step ⟨rfl,rfl⟩⟩
    · intro _ _ _ _ _ _ eq; contradiction
    · intro _ _ _ _ _ _ step rest w eq
      obtain ⟨n,tail⟩ := rest w eq
      exact ⟨n+1,inspect_body step tail⟩
  exact result v rfl

theorem Created.lookup {xs : SetData} (made : Created p h f v xs) :
    ∃ id, v = .object id ∧
      f.objects id = some {base := Ordinary.create (some p.r.setProto), setStorage := some (.load xs)} := by
  obtain ⟨id,_,rfl,rfl⟩ := made
  exact ⟨id,rfl,Heap.get_set ..⟩

def Setup (p : Context) (h m : Heap) (initial : SetData) :=
  Runs p.δ h (interpret (getSetRecord p.r.options p.other)) m (.ok p.record) ∧
  Seen p m initial

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {other : Value}

theorem begin_loop {op : SetOp}
    (run : Runs δ h (setCombine r obj op other) f (.ok v)) :
    ∃ record m xs n, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m xs ∧ Chain p f v n m (start op xs record.size) := by
  rw [CollectionKeys.Combine.indexed,code] at run
  obtain ⟨m,record,got,rest⟩ := normal run
  obtain ⟨mid,xs,read,loop⟩ := normal rest
  have eq := (read_entries read).1
  subst mid
  obtain ⟨n,proof⟩ := chain (p := ⟨δ,r,obj,other,record⟩) loop
  exact ⟨record,m,xs,n,⟨got,read⟩,proof⟩

end Ecma262.CollectionOrder
