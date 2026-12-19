module

public import Ecma262.Runtime.TypedConstructorsCopy

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer CollectionKeys
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {a : PendingTypedArray} {src : ObjectId}

def item (r : Realm) (a : PendingTypedArray) (v : Value × Nat) :=
  typedArraySetElement r a.obj (Number.ofInt v.2) v.1

def indexed (r : Realm) (a : PendingTypedArray) (source : ObjectId) (i : Nat) : Program Unit := do
  let value ← get source (← indexKey i)
  typedArraySetElement r a.obj (Number.ofInt i) value

theorem element_source (r : Realm) (a : PendingTypedArray) (src : ObjectId) :
    initializeTypedArrayFromElements r a src = (do
      let method ← getMethod r (.object src) (.sym r.iteratorSymbol)
      if let some fn := method then
        let it ← getIteratorFromMethod (.object src) fn
        let items ← it.toList r
        allocateTypedArrayBuffer r a items.length
        drive (item r a) items.zipIdx
        return ()
      else
        let n ← lengthOfArrayLike r src
        allocateTypedArrayBuffer r a n
        drive (indexed r a src) (List.range n)
        return ()) := by
  simp only [initializeTypedArrayFromElements,drive,indexed,item,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,List.range_eq_range',
    Bind.bind,Program.bind_assoc]
  rfl

def Backed (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (n : Nat) (h f : Heap) :=
  ∃ last b cell, Runs δ h (allocateArrayBuffer r r.arrayBufferConstructor (a.element.size * n))
    last (.ok b) ∧ last.objects a.obj = some cell ∧
      f = last.set a.obj (cell.attachView (fixedTypedArray b a.element 0 n))

theorem backed_iff {n : Nat} :
    Runs δ h (allocateTypedArrayBuffer r a n) f (.ok ()) ↔ Backed δ r a n h f := by
  unfold allocateTypedArrayBuffer
  constructor
  · intro run
    obtain ⟨_,_,made,tail⟩ := normal run
    obtain ⟨_,live,done⟩ := attach_iff.mp tail
    exact ⟨_,_,_,made,live,done⟩
  · rintro ⟨_,_,_,made,live,done⟩
    exact Runs.bind_normal made (attach_iff.mpr ⟨_,live,done⟩)

def Item (δ : Dispatch) (r : Realm) (a : PendingTypedArray)
    (v : Value × Nat) (h f : Heap) :=
  Runs δ h (typedArraySetElement r a.obj (Number.ofInt v.2) v.1) f (.ok ())

def Indexed (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (src : ObjectId)
    (i : Nat) (h f : Heap) :=
  ∃ x k y v, Runs δ h (indexKey i) x (.ok k) ∧ Runs δ x (get src k) y (.ok v) ∧
    Runs δ y (typedArraySetElement r a.obj (Number.ofInt i) v) f (.ok ())

theorem indexed_iff {i : Nat} :
    Runs δ h (indexed r a src i) f (.ok ()) ↔ Indexed δ r a src i h f := by
  unfold indexed
  constructor
  · intro run
    obtain ⟨_,_,key,tail⟩ := normal run
    obtain ⟨_,_,read,set⟩ := normal tail
    exact ⟨_,_,_,_,key,read,set⟩
  · rintro ⟨_,_,_,_,key,read,set⟩
    exact Runs.bind_normal key (Runs.bind_normal read set)

def Elements (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (src : ObjectId) (h f : Heap) :=
  ∃ m method, Runs δ h (getMethod r (.object src) (.sym r.iteratorSymbol)) m (.ok method) ∧
    match method with
    | some fn =>
      ∃ x it y vs start, Runs δ m (getIteratorFromMethod (.object src) fn) x (.ok it) ∧
        Runs δ x (it.toList r) y (.ok vs) ∧ Backed δ r a vs.length y start ∧
        Steps (Item δ r a) vs.zipIdx start f
    | none =>
      ∃ x n start, Runs δ m (lengthOfArrayLike r src) x (.ok n) ∧ Backed δ r a n x start ∧
        Steps (Indexed δ r a src) (List.range n) start f

/-- Iterable values are collected to completion before buffer allocation.
For array-like objects, the indexed Gets happen after allocation and
interleave with conversion and writes. -/
theorem elements_iff :
    Runs δ h (initializeTypedArrayFromElements r a src) f (.ok ()) ↔ Elements δ r a src h f := by
  rw [element_source]
  have itemRun {i h m} : Runs δ h (item r a i) m (.ok ()) ↔ Item δ r a i h m := Iff.rfl
  constructor
  · intro run
    obtain ⟨m,method,lookup,tail⟩ := normal run
    refine ⟨m,method,lookup,?_⟩
    cases method with
    | some fn =>
      obtain ⟨_,_,iterator,tail⟩ := normal tail
      obtain ⟨_,_,items,tail⟩ := normal tail
      obtain ⟨_,⟨⟩,allocate,tail⟩ := normal tail
      obtain ⟨_,⟨⟩,write,last⟩ := normal tail
      cases last
      exact ⟨_,_,_,_,_,iterator,items,backed_iff.mp allocate,(drive_iff itemRun).mp write⟩
    | none =>
      obtain ⟨_,_,len,tail⟩ := normal tail
      obtain ⟨_,⟨⟩,allocate,tail⟩ := normal tail
      obtain ⟨_,⟨⟩,write,last⟩ := normal tail
      cases last
      exact ⟨_,_,_,len,backed_iff.mp allocate,(drive_iff indexed_iff).mp write⟩
  · rintro ⟨m,method,lookup,tail⟩
    apply Runs.bind_normal lookup
    cases method with
    | some fn =>
      obtain ⟨_,_,_,_,_,iterator,items,allocate,write⟩ := tail
      exact Runs.bind_normal iterator (Runs.bind_normal items (Runs.bind_normal
        (backed_iff.mpr allocate) (Runs.bind_normal ((drive_iff itemRun).mpr write) .done)))
    | none =>
      obtain ⟨_,_,_,len,allocate,write⟩ := tail
      exact Runs.bind_normal len (Runs.bind_normal (backed_iff.mpr allocate)
        (Runs.bind_normal ((drive_iff indexed_iff).mpr write) .done))

end Ecma262.Runtime.TypedConstructors
