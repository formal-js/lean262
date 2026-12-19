module

public import Ecma262.Runtime.ArraySplice.Counts
public import Ecma262.Runtime.ArrayPublic.Species

@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords OperatorsAudit ArrayMoves
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- A schedule fixes positions only. Every property test, lookup, write
and deletion acts on the live heap reached at that point. -/
inductive Action where
  | sparse (o dest : ObjectId) (i j : Nat)
  | retain (o dest : ObjectId) (i : Nat)
  | dense (o dest : ObjectId) (i j : Nat)
  | move (o : ObjectId) (i j : Nat)
  | erase (o : ObjectId) (i : Nat)
  | assign (o : ObjectId) (i : Nat) (v : Value)
  | insert (o : ObjectId) (i : Nat) (v : Value)
  | length (o : ObjectId) (n : Nat)

/-- The deleted array for splice is species-selected and may alias
the source. A missing property skips both Get and DefineOwnProperty.
The fresh result of toSpliced uses Get even for a missing property. -/
def act (δ : Dispatch) : Action → Effect Unit
  | .sparse o a i j =>
    followed (render i) fun src =>
    followed (method δ o (.has src)) fun present =>
      if present then
        followed (method δ o (.get src (.object o))) fun v =>
        followed (render j) fun dst =>
          ArrayMoves.update δ a (.defineOwn dst (dataDescriptor v))
      else success ()
  | .retain o a i =>
    followed (render i) fun key =>
    followed (method δ o (.get key (.object o))) fun v =>
      ArrayMoves.update δ a (.defineOwn key (dataDescriptor v))
  | .dense o a i j =>
    followed (render j) fun dst =>
    followed (render i) fun src =>
    followed (method δ o (.get src (.object o))) fun v =>
      ArrayMoves.update δ a (.defineOwn dst (dataDescriptor v))
  | .move o i j => ArrayMoves.move δ o i j
  | .erase o i => followed (render i) fun k => ArrayMoves.update δ o (.delete k)
  | .assign o i v => followed (render i) fun k => put δ o k v
  | .insert a i v => followed (render i) fun k =>
      ArrayMoves.update δ a (.defineOwn k (dataDescriptor v))
  | .length o n => put δ o lengthKey (.number (Number.ofInt n))

def steps (δ : Dispatch) : List Action → Effect Unit
  | [] => success ()
  | x :: xs => followed (act δ x) fun _ => steps δ xs

variable {δ : Dispatch} {xs ys : List Action} {h z : Heap} {e : Abrupt}

theorem append (xs ys : List Action) :
    steps δ (xs ++ ys) = followed (steps δ xs) fun _ => steps δ ys := by
  induction xs with
  | nil => simp only [List.nil_append,steps,followed_success]
  | cons x xs ih => simp only [List.cons_append,steps,ih,followed_assoc]

inductive Prefix (δ : Dispatch) : List Action → Heap → Heap → Prop
  | nil {h : Heap} : Prefix δ [] h h
  | cons {h m z : Heap} {xs : List Action} (first : act δ x h m (.ok ())) (rest : Prefix δ xs m z) :
      Prefix δ (x :: xs) h z

theorem steps_ok : steps δ xs h z (.ok ()) ↔ Prefix δ xs h z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · rintro ⟨rfl,_⟩; exact .nil
    · intro p; cases p; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [steps,followed_ok]
    constructor
    · rintro ⟨_,⟨⟩,a,b⟩; exact .cons a (ih.mp b)
    · intro p; cases p with
      | cons first rest => exact ⟨_,_,first,ih.mpr rest⟩

/-- An abrupt completion has exactly a successful prefix and a failing
action. Nothing following that action is run and no heap is rolled back. -/
theorem steps_error :
    steps δ xs h z (.error e) ↔
      ∃ before x after m, xs = before ++ x :: after ∧ Prefix δ before h m ∧
        act δ x m z (.error e) := by
  induction xs generalizing h with
  | nil => simp [steps,success]
  | cons x xs ih =>
    rw [steps,followed_error]
    constructor
    · rintro (fail|⟨m,⟨⟩,first,rest⟩)
      · exact ⟨[],x,xs,h,rfl,.nil,fail⟩
      obtain ⟨before,y,after,last,rfl,pre,fail⟩ := ih.mp rest
      exact ⟨x::before,y,after,last,rfl,.cons first pre,fail⟩
    · rintro ⟨before,y,after,m,eq,pre,fail⟩
      cases pre with
      | nil => cases eq; exact .inl fail
      | cons first rest =>
        cases eq
        exact .inr ⟨_,_,first,ih.mpr ⟨_,_,_,_,rfl,rest,fail⟩⟩

def yields (op : Effect Unit) : Effect (ForInStep PUnit) :=
  followed op fun _ => success (.yield .unit)

theorem loop {body : α → PUnit → Program (ForInStep PUnit)} {f : α → Action}
    (xs : List α) (one : ∀ x, run δ (body x .unit) = yields (act δ (f x))) :
    run δ (forIn xs .unit body) = steps δ (xs.map f) := by
  induction xs with
  | nil => exact run_done _
  | cons x xs ih =>
    simp only [List.forIn_cons,Bind.bind,run_bind,one,yields,followed_assoc,followed_success,
      List.map_cons,steps]
    exact congrArg (followed (act δ (f x))) (funext fun _ => ih)

end Ecma262.Runtime.ArraySplice
