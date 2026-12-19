module

public import Ecma262.Runtime.ViewConstructorsCreation

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {args : List Value} {kind : ViewElement} {offset little value : Value}

def Fits (w : DataViewWitness) : Prop :=
  ∃ n, w.cached = some n ∧ w.view.byteOffset ≤ n ∧
    ∀ k, w.view.byteLength = some k → w.view.byteOffset + k ≤ n

theorem fits (w : DataViewWitness) : w.outOfBounds = false ↔ Fits w := by
  unfold Fits DataViewWitness.outOfBounds
  cases w.cached <;> cases w.view.byteLength <;> simp <;> omega

theorem visible (w : DataViewWitness) (cached : w.cached = some n) (inside : Fits w) :
    w.byteOffset = w.view.byteOffset ∧ w.byteLength = w.view.byteLength.getD (n - w.view.byteOffset) := by
  have good := (fits w).mpr inside
  simp only [DataViewWitness.byteOffset,DataViewWitness.byteLength,good,Bool.false_eq_true,
    ite_false,dite_true,true_and]
  cases w; cases cached; rfl

theorem invalid (w : DataViewWitness) (bad : ¬ Fits w) (i : Nat) (t : Buffer.Element) :
    w.byteOffset = 0 ∧ w.byteLength = 0 ∧ checkedViewIndex w i t = .error .typeError := by
  have yes : w.outOfBounds = true := by
    cases h : w.outOfBounds
    · exact (bad ((fits w).mp h)).elim
    · rfl
  simp [DataViewWitness.byteOffset,DataViewWitness.byteLength,yes,checkedViewIndex]

theorem in_range (inside : Fits w) (i : Nat) (t : Buffer.Element) :
    checkedViewIndex w i t = if i + t.size ≤ w.byteLength then .ok (w.view.byteOffset + i)
      else .error .rangeError := by
  have ok := (fits w).mpr inside
  simp only [checkedViewIndex,DataViewWitness.byteLength,ok,dite_true]
  split <;> split <;> first | rfl | omega

theorem address (ok : checkedViewIndex w j kind.type = .ok start) :
    ∃ n, w.cached = some n ∧ start = w.view.byteOffset + j ∧
      j + kind.type.size ≤ w.byteLength ∧ start + kind.type.size ≤ n := by
  by_cases yes : Fits w
  · rw [in_range yes] at ok
    split at ok
    · rename_i bound
      cases ok
      obtain ⟨n,cached,lo,hi⟩ := yes
      refine ⟨n,cached,rfl,bound,?_⟩
      rw [(visible _ cached ⟨n,cached,lo,hi⟩).2] at bound
      cases fixed : w.view.byteLength with
      | none => simp [fixed] at bound; omega
      | some k => have := hi k fixed; simp [fixed] at bound; omega
    · contradiction
  · rw [(invalid _ yes j kind.type).2.2] at ok; contradiction

theorem zero_end (o buf : ObjectId) (n : Nat) (len : Option Nat) (ok : len = none ∨ len = some 0) :
    let w : DataViewWitness := ⟨o,⟨buf,n,len⟩,some n⟩
    Fits w ∧ w.byteLength = 0 ∧ w.byteOffset = n := by
  intro w
  have yes : Fits w := by
    refine ⟨n,rfl,Nat.le_refl n,?_⟩
    rcases ok with rfl|rfl <;> simp [w]
  obtain ⟨a,b⟩ := visible w (n := n) rfl yes
  refine ⟨yes,?_,a⟩
  rw [b]
  rcases ok with rfl|rfl <;> simp [w]

def readAt (view : DataViewSlots) (k : ViewElement) (i : Nat)
    (endian : Bool) (record : DataViewWitness) : Program Value := do
  let position ← Program.fromResult (checkedViewIndex record i k.type)
  return typedValue (← getValueFromBuffer view.buffer position k.type false .unordered (some endian))

def writeAt (view : DataViewSlots) (k : ViewElement) (i : Nat) (num : Numeric)
    (endian : Bool) (record : DataViewWitness) : Program Unit := do
  let position ← Program.fromResult (checkedViewIndex record i k.type)
  setValueInBuffer view.buffer position k.type num false .unordered (some endian)

def littleArgument (k : ViewElement) (args : List Value) (idx : Nat) :=
  if k.type.size = 1 then Value.boolean true else argument args idx

theorem get_method (r : Realm) (k : ViewElement) (recv : Value) (args : List Value) :
    dataViewMethod r (.get k) recv args =
    getViewValue r recv (argument args 0) (littleArgument k args 1) k.type := rfl

theorem set_method (r : Realm) (k : ViewElement) (recv : Value) (args : List Value) :
    dataViewMethod r (.set k) recv args =
    Program.bind (setViewValue r recv (argument args 0) (littleArgument k args 2) k.type (argument args 1))
      (fun _ => .done .undefined) := rfl

/-- The checked address is computed only after index conversion and
the unordered witness read, including any coercion side effects. -/
theorem get_iff (found : h.objects o = some c) (slot : c.dataView = some v) :
    Runs δ h (getViewValue r (.object o) offset little kind.type) final out ↔
    Runs δ h (Program.bind (interpret (toIndex r.options offset)) (fun i =>
      Program.bind (makeDataViewWithBufferWitnessRecord o .unordered)
        (readAt v kind i (little.toBoolean r.options.web)))) final out := by
  apply (read_view found slot (k := fun view =>
    Program.bind (interpret (toIndex r.options offset)) (fun i =>
      Program.bind (makeDataViewWithBufferWitnessRecord o .unordered)
        (readAt view kind i (little.toBoolean r.options.web)))))

/-- The value conversion in a setter also precedes the witness.
An ill-typed value can therefore throw before any length read. -/
theorem set_iff (found : h.objects o = some c) (slot : c.dataView = some v) :
    Runs δ h (setViewValue r (.object o) offset little kind.type value) final out ↔
    Runs δ h (Program.bind (interpret (toIndex r.options offset)) (fun i =>
      Program.bind (typedArrayConvert r kind.type value) (fun num =>
        Program.bind (makeDataViewWithBufferWitnessRecord o .unordered)
          (writeAt v kind i num (little.toBoolean r.options.web))))) final out := by
  apply (read_view found slot (k := fun view =>
    Program.bind (interpret (toIndex r.options offset)) (fun i =>
      Program.bind (typedArrayConvert r kind.type value) (fun num =>
        Program.bind (makeDataViewWithBufferWitnessRecord o .unordered)
          (writeAt view kind i num (little.toBoolean r.options.web))))))

theorem read_success (ok : checkedViewIndex w j kind.type = .ok start)
    (view : DataViewSlots) (endian : Bool) :
    readAt view kind j endian w = Program.bind
      (getValueFromBuffer view.buffer start kind.type false .unordered (some endian))
      (fun n => .done (typedValue n)) := by
  unfold readAt; rw [ok]; rfl

theorem write_success (ok : checkedViewIndex w j kind.type = .ok start)
    (view : DataViewSlots) (num : Numeric) (endian : Bool) :
    writeAt view kind j num endian w =
      setValueInBuffer view.buffer start kind.type num false .unordered (some endian) := by
  unfold writeAt; rw [ok]; rfl

theorem read_failure (bad : checkedViewIndex w j kind.type = .error reason)
    (view : DataViewSlots) (endian : Bool) :
    readAt view kind j endian w = .raise reason := by unfold readAt; rw [bad]; rfl

theorem write_failure (bad : checkedViewIndex w j kind.type = .error reason)
    (view : DataViewSlots) (num : Numeric) (endian : Bool) :
    writeAt view kind j num endian w = .raise reason := by unfold writeAt; rw [bad]; rfl

end Ecma262.Runtime.ViewConstructors
