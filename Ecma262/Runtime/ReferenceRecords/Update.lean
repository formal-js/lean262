module

public import Ecma262.Runtime.ReferenceRecords.Operators

@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap}
    {base raw result : Value} {recv : Option Value} {strict inc postfixForm : Bool}

/-- An update of a computed property uses exactly the key selected by the first
ToPropertyKey. The target may be boxed twice, and conversions and accessors
all run on the heap left by the preceding step. -/
theorem update_property_iff :
    Runs δ h (update r (.done (property base raw recv strict)) false inc postfixForm)
        final (.ok result) ↔
      ∃ boxed obj keyed k readHeap v numHeap old boxed' obj' ok,
        objectFor r base h boxed (.ok obj) ∧
        convert δ r raw boxed keyed (.ok k) ∧
        method δ obj (.get k (recv.getD base)) keyed readHeap (.ok v) ∧
        Runs δ readHeap (interpret (toNumeric r.options v)) numHeap (.ok old) ∧
        objectFor r base numHeap boxed' (.ok obj') ∧
        method δ obj' (.set k (changed inc old) (recv.getD base)) boxed' final (.ok ok) ∧
        (strict = false ∨ ok = true) ∧
        result = (if postfixForm then before old else changed inc old) := by
  change run δ _ h final _ ↔ _
  rw [run_update,run_done,followed_success]
  simp only [updateAction,Bool.false_eq_true,ite_false,followed_ok,success,Except.ok.injEq,
    ← run_get,← run_put]
  constructor
  · rintro ⟨rh,⟨v,ref⟩,read,nh,old,num,fh,⟨⟩,write,rfl,rfl⟩
    obtain ⟨b,o,q,k,box,key,access,rfl⟩ := get_ok.mp read
    obtain ⟨b',o',q',k',ok,box',key',set,allowed⟩ := put_ok.mp write
    rw [normalized] at key'
    obtain ⟨rfl,eq⟩ := key'
    cases eq
    exact ⟨b,o,q,k,rh,v,nh,old,q',o',ok,box,key,access,num,box',set,allowed,rfl⟩
  · rintro ⟨b,o,q,k,rh,v,nh,old,b',o',ok,box,key,access,num,box',set,allowed,rfl⟩
    refine ⟨rh,(v,property base (keyValue k) recv strict),get_ok.mpr ⟨b,o,q,k,box,key,access,rfl⟩,
      nh,old,num,final,(),put_ok.mpr ⟨b',o',b',k,ok,box',?_,set,allowed⟩,rfl,rfl⟩
    rw [normalized]
    exact ⟨rfl,rfl⟩

/-- Simple assignment performs no implicit read. The right-hand side can
change the state inspected by ToObject and ToPropertyKey. -/
theorem assign_property_iff {rhs : AssignmentRhs} :
    Runs δ h (assign r (.done (property base raw recv strict)) false none rhs)
        final (.ok result) ↔
      ∃ rhsHeap boxed obj keyed k ok,
        Runs δ h (rhs.evaluate r none) rhsHeap (.ok result) ∧
        objectFor r base rhsHeap boxed (.ok obj) ∧
        convert δ r raw boxed keyed (.ok k) ∧
        method δ obj (.set k result (recv.getD base)) keyed final (.ok ok) ∧
        (strict = false ∨ ok = true) := by
  change run δ _ h final _ ↔ _
  rw [run_assign,run_done,followed_success]
  simp only [Bool.false_eq_true,ite_false,followed_ok,success,Except.ok.injEq,← run_put]
  constructor
  · rintro ⟨rh,v,right,fh,⟨⟩,write,rfl,rfl⟩
    obtain ⟨b,o,q,k,ok,box,key,set,allowed⟩ := put_ok.mp write
    exact ⟨rh,b,o,q,k,ok,right,box,key,set,allowed⟩
  · rintro ⟨rh,b,o,q,k,ok,right,box,key,set,allowed⟩
    exact ⟨rh,result,right,final,(),put_ok.mpr ⟨b,o,q,k,ok,box,key,set,allowed⟩,rfl,rfl⟩

end Ecma262.Runtime.ReferenceRecords
