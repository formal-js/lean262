module

public import Ecma262.CollectionOrder.Predicates
public import Ecma262.CollectionOrder.Each
public import Ecma262.CollectionOrder.Stable
public import Ecma262.CollectionOrder.Walk
public import Ecma262.CollectionOrder.Iterate

@[expose] public section

/-!
Order of Set results in the pinned draft, spec.html 44514–44545,
44600–44715, 44735–44780. The theorems start at the real setCombine
program, after the built-in's RequireInternalSlot check. Each trace includes
the complete observable calls in the relevant branch, with their actual
initial and final heaps. No assumption that other is a Set, or even that
its iterator and has method agree, is made.
-/
namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime CollectionKeys.Combine

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {other : Value}
    {h f : Heap} {v : Value}

/-- Eliminate the actual Set prototype dispatch and both initial slot
checks without changing the heap seen by GetSetRecord. -/
theorem from_method {iter : Realm → ObjectId → Bool → Program Value}
    {op : SetOp} {args : List Value}
    (run : Runs δ h (setMethodWith iter r (.combine op) (.object obj) args) f (.ok v)) :
    Runs δ h (setCombine r obj op (argument args 0)) f (.ok v) := by
  unfold setMethodWith at run
  obtain ⟨_,_,req,rest⟩ := normal run
  rw [requireObject] at req
  cases req
  obtain ⟨_,_,read,go⟩ := normal rest
  obtain rfl := (read_entries read).1
  exact go

/-- Difference retains original receiver order on both branches, even with
reentrant mutation. The validity hypothesis applies at the copy following
GetSetRecord; the post-iterator receiver need not be the same. -/
theorem difference (copies : Copies δ r h obj .difference other)
    (run : Runs δ h (setCombine r obj .difference other) f (.ok v)) :
    ∃ record m initial last result, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧ Created p last f v result ∧
      (if record.size.ge (size initial) then
        ∃ tests, Calls p m tests last ∧ tests.map Prod.fst = keys initial ∧
          keys result = kept tests
       else
        ∃ it copy events, Iteration p it m copy events last ∧
          keys result = (keys initial).filter fun k => !(incoming events).contains k) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  have ok := (copies m record setup.1 xs setup.2).1 rfl
  cases branch : record.size.ge (size xs) <;> simp only [start,branch,Bool.false_eq_true,
    ite_false,ite_true] at loop
  · obtain ⟨it,copy,events,last,result,steps,made,hist⟩ :=
      iterator_order (op := .difference) (base := fun _ => xs) trivial loop
    refine ⟨record,m,xs,last,result,setup,made,?_⟩
    simp only [branch,Bool.false_eq_true,ite_false]
    exact ⟨it,copy,events,steps,difference_keys hist ok⟩
  · obtain ⟨tests,last,result,steps,made,order,out⟩ :=
      difference_walk (before := []) loop ok (by simp)
    refine ⟨record,m,xs,last,result,setup,made,?_⟩
    simp only [branch,ite_true]
    exact ⟨tests,steps,order,out⟩

/-- Intersection preserves first successful visit order. When sizes tie,
the live receiver drives the visits. For a smaller other, iterator yield
order controls the result and membership is tested *after* each yield. -/
theorem intersection (run : Runs δ h (setCombine r obj .intersection other) f (.ok v)) :
    ∃ record m initial last result, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧ Created p last f v result ∧
      (if record.size.ge (size initial) then
        ∃ tests final, Traversed p m 0 tests last final ∧
          keys result = (positive tests).eraseDups
       else
        ∃ it copy events, Iteration p it m copy events last ∧
          keys result = (accepted events).eraseDups) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  cases branch : record.size.ge (size xs) <;> simp only [start,branch,Bool.false_eq_true,
    ite_false,ite_true] at loop
  · obtain ⟨it,copy,events,last,result,steps,made,hist⟩ :=
      iterator_order (op := .intersection) (base := fun _ => []) trivial loop
    refine ⟨record,m,xs,last,result,setup,made,?_⟩
    simp only [branch,Bool.false_eq_true,ite_false]
    exact ⟨it,copy,events,steps,by simpa using intersection_keys hist⟩
  · obtain ⟨tests,last,after,result,steps,made,out⟩ := intersection_walk loop
    refine ⟨record,m,xs,last,result,setup,made,?_⟩
    simp only [branch,ite_true]
    exact ⟨tests,after,steps,by simpa using out⟩

/-- All keys in the post-GetIterator copy precede all new keys; among new
keys the first occurrence of each canonical key fixes its position. -/
theorem union (run : Runs δ h (setCombine r obj .union other) f (.ok v)) :
    ∃ record m initial it copy events last result, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧ Iteration p it m copy events last ∧ Created p last f v result ∧
      keys result = extend (keys copy) (incoming events) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  obtain ⟨it,copy,events,last,result,steps,made,hist⟩ :=
    iterator_order (op := .union) (base := id) trivial loop
  exact ⟨record,m,xs,it,copy,events,last,result,setup,steps,made,union_keys hist⟩

/-- Unlike union, a later yield can undo an insertion if the receiver
changed. The final order follows all actual deletions and insertions. -/
theorem symmetricDifference
    (run : Runs δ h (setCombine r obj .symmetricDifference other) f (.ok v)) :
    ∃ record m initial it copy events last result, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧ Iteration p it m copy events last ∧ Created p last f v result ∧
      keys result = symmetric (keys copy) events := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  obtain ⟨it,copy,events,last,result,steps,made,hist⟩ :=
    iterator_order (op := .symmetricDifference) (base := id) trivial loop
  exact ⟨record,m,xs,it,copy,events,last,result,setup,steps,made,symmetric_keys hist⟩

end Ecma262.CollectionOrder
