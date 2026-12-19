module

public import Ecma262.Runtime.ViewConstructorsWitness

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing BufferConstructors
open CollectionKeys.Methods (read_at write_at)
open EnvironmentRecords (required_iff finish_iff)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {requested : Value} {args : List Value}

def slots : List String := ["DataView","ViewedArrayBuffer","ByteLength","ByteOffset"]

def empty (p : ObjectId) := ordinaryWithSlots (some p) slots

theorem fields (p : ObjectId) (v : DataViewSlots) :
    Instances.FreshOrdinary (filled p v) p ∧ (filled p v).undefinedSlots = [] ∧
      (filled p v).hasInternalSlot .DataView = true ∧ (filled p v).dataView = some v :=
  ⟨Instances.skeleton p [],rfl,rfl,rfl⟩

def publish (obj : ObjectId) (v : DataViewSlots) : Program ObjectId := do
  write obj {(← read obj).initializeSlots slots with dataView := some v}
  return obj

def validate (obj : ObjectId) (v : DataViewSlots) (requested : Value) (second : Nat) :
    Program ObjectId := do
  if v.byteOffset > second then return ← .raise .rangeError
  if requested ≠ .undefined then
    let n ← required v.byteLength
    if v.byteOffset + n > second then return ← .raise .rangeError
  publish obj v

def recheck (v : DataViewSlots) (requested : Value) (obj : ObjectId) : Program ObjectId := do
  if (← bufferSlots v.buffer).detached then return ← .raise .typeError
  validate obj v requested (← arrayBufferByteLength v.buffer .sc)

def select (r : Realm) (requested : Value) (fixed : Bool) (offset first : Nat) :
    Program (Option Nat) := do
  if requested = .undefined then
    pure (if fixed then some (first - offset) else none)
  else
    let n ← interpret (toIndex r.options requested)
    if offset + n > first then return ← .raise .rangeError
    pure (some n)

def afterFirst (r : Realm) (nt buf : ObjectId) (offset : Nat) (requested : Value)
    (fixed : Bool) (first : Nat) : Program ObjectId := do
  if offset > first then return ← .raise .rangeError
  let size ← select r requested fixed offset first
  let obj ← ordinaryCreateFromConstructor r nt Realm.dataViewProto slots
  recheck ⟨buf,offset,size⟩ requested obj

def afterOffset (r : Realm) (nt buf : ObjectId) (requested : Value) (offset : Nat) :
    Program ObjectId := do
  let b ← bufferSlots buf
  if b.detached then return ← .raise .typeError
  afterFirst r nt buf offset requested b.fixed (← arrayBufferByteLength buf .sc)

theorem factor (r : Realm) (nt : ObjectId) (args : List Value) :
    dataViewConstructor r (some nt) args = (do
      let buf ← requireObject (argument args 0)
      unless (← read buf).buffer.isSome do return ← .raise .typeError
      let offset ← interpret (toIndex r.options (argument args 1))
      afterOffset r nt buf (argument args 2) offset) := by
  have distribute {α β : Type} (test : Prop) [Decidable test] (x y : Program α)
      (k : α → Program β) :
      Program.bind (if test then x else y) k =
        if test then Program.bind x k else Program.bind y k := by split <;> rfl
  simp only [dataViewConstructor,afterOffset,afterFirst,select,Bind.bind,
    Program.bind_assoc,distribute]
  rfl

def Selected (δ : Dispatch) (r : Realm) (requested : Value) (fixed : Bool)
    (start n : Nat) (h final : Heap) (limit : Option Nat) : Prop :=
  if requested = .undefined then
    final = h ∧ limit = if fixed then some (n-start) else none
  else
    ∃ len, Runs δ h (interpret (toIndex r.options requested)) final (.ok len) ∧
      start + len ≤ n ∧ limit = some len

theorem select_iff {fixed : Bool} :
    Runs δ h (select r requested fixed start n) final (.ok limit) ↔
      Selected δ r requested fixed start n h final limit := by
  unfold select Selected
  split
  · constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  · constructor
    · intro run
      obtain ⟨_,len,index,rest⟩ := Allocation.split run
      split at rest
      · cases rest
      rename_i bound
      cases rest
      exact ⟨_,index,Nat.le_of_not_gt bound,rfl⟩
    · rintro ⟨len,index,bound,rfl⟩
      apply Runs.bind_normal index
      rw [ite_eq_right (Nat.not_lt.mpr bound)]
      exact .done

theorem validate_iff (live : h.objects o = some (empty p)) :
    Runs δ h (validate o v requested n) final (.ok buf) ↔
      v.byteOffset ≤ n ∧ (requested ≠ .undefined → ∃ k, v.byteLength = some k ∧ v.byteOffset + k ≤ n) ∧
      final = h.set o (filled p v) ∧ buf = o := by
  have write : Runs δ h (publish o v) final (.ok buf) ↔
      final = h.set o (filled p v) ∧ buf = o := by
    simp only [publish,Bind.bind,read_at live,write_at live]
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  unfold validate
  split
  · rename_i over
    exact ⟨fun bad => (by cases bad),fun yes => False.elim ((Nat.not_le.mpr over) yes.1)⟩
  rename_i fits
  rw [and_iff_right (Nat.le_of_not_gt fits)]
  by_cases given : requested ≠ .undefined
  · rw [ite_eq_left given]
    simp only [Bind.bind,required_iff]
    constructor
    · rintro ⟨k,eq,rest⟩
      split at rest
      · cases rest
      rename_i good
      exact ⟨fun _ => ⟨k,eq,Nat.le_of_not_gt good⟩,write.mp rest⟩
    · rintro ⟨bound,done⟩
      obtain ⟨k,eq,good⟩ := bound given
      refine ⟨k,eq,?_⟩
      rw [ite_eq_right (Nat.not_lt.mpr good)]
      exact write.mpr done
  · rw [ite_eq_right given,and_iff_right (fun h => (given h).elim)]
    exact write

/-- The second check uses the current backing after prototype lookup.
A failure here leaves the fresh, as yet uninitialized cell in the heap. -/
theorem recheck_iff (live : h.objects o = some (empty p)) :
    Runs δ h (recheck v requested o) final (.ok buf) ↔
    ∃ s secondHeap second, Runs δ h (bufferSlots v.buffer) h (.ok s) ∧ s.detached = false ∧
      Runs δ h (arrayBufferByteLength v.buffer .sc) secondHeap (.ok second) ∧ v.byteOffset ≤ second ∧
      (requested ≠ .undefined → ∃ k, v.byteLength = some k ∧ v.byteOffset + k ≤ second) ∧
      final = secondHeap.set o (filled p v) ∧ buf = o := by
  unfold recheck
  constructor
  · intro run
    obtain ⟨seen,s,read,rest⟩ := Allocation.split run
    have same := (slots_frame read).1
    subst seen
    split at rest
    · cases rest
    rename_i ok
    obtain ⟨_,second,len,last⟩ := Allocation.split rest
    exact ⟨_,_,_,read,Bool.eq_false_iff.mpr ok,len,
      (validate_iff (p := p) (h := _) (show _ = some (empty p) from congrFun (length_frame len).1 o |>.trans live)).mp last⟩
  · rintro ⟨s,mid,second,read,ok,len,good⟩
    apply Runs.bind_normal read
    rw [ok,ite_eq_right (by decide)]
    apply Runs.bind_normal len
    apply (validate_iff (p := p) (by rw [(length_frame len).1]; exact live)).mpr
    exact good

end Ecma262.Runtime.ViewConstructors
