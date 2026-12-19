module

public import Ecma262.Runtime.TypedConstructorsAllocation

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer CollectionKeys
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- The byte offset alignment check precedes all three successful cases.
The no-length case uses the remainder of a fixed buffer. A resizable
buffer instead carries both auto slots, even at the current end. -/
def Layout (b : ObjectId) (e : Element) (fixed : Bool) (cap off : Nat)
    (request : Option Nat) (view : TypedArraySlots) : Prop :=
  match request with
  | some n => off + n * e.size ≤ cap ∧ view = fixedTypedArray b e off n
  | none =>
    off ≤ cap ∧ if fixed then
      cap % e.size = 0 ∧ view = fixedTypedArray b e off ((cap - off) / e.size)
    else view = ⟨b,e,off,none,none⟩

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {a : PendingTypedArray} {b : ObjectId}
  {e : Element} {cap off : Nat} {fixed : Bool} {request : Option Nat}
  {view : TypedArraySlots} {offset len : Value}

theorem layout_iff (aligned : off % e.size = 0) :
    typedArrayLayout b e fixed cap off request = .ok view ↔
      Layout b e fixed cap off request view := by
  cases request with
  | some n =>
    by_cases fit : off + n * e.size ≤ cap
    · simp only [typedArrayLayout,Layout,Nat.not_lt.mpr fit,ite_false,fit,true_and]
      exact ⟨fun h => by cases h; rfl,fun h => h ▸ rfl⟩
    · simp only [typedArrayLayout,Layout,Nat.lt_of_not_ge fit,ite_true,fit,false_and]
      exact iff_false_intro nofun
  | none =>
    by_cases fit : off ≤ cap
    · cases fixed with
      | false =>
        simp only [typedArrayLayout,Layout,Nat.not_lt.mpr fit,ite_false,fit,true_and,
          Bool.not_false,ite_true,Bool.false_eq_true]
        exact ⟨fun h => by cases h; rfl,fun h => h ▸ rfl⟩
      | true =>
        by_cases multiple : cap % e.size = 0
        · have bytes : (cap - off) / e.size * e.size = cap - off :=
            Nat.div_mul_cancel (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero multiple)
              (Nat.dvd_of_mod_eq_zero aligned))
          simp only [typedArrayLayout,Layout,Nat.not_lt.mpr fit,ite_false,fit,true_and,
            Bool.not_true,ite_true,Bool.false_eq_true,multiple,ne_eq,not_true,
            fixedTypedArray,bytes]
          exact ⟨fun h => by cases h; rfl,fun h => h ▸ rfl⟩
        · simp only [typedArrayLayout,Layout,Bool.not_true,Bool.false_eq_true,
            ne_eq,multiple,not_false_eq_true,ite_true,ite_false,false_and,and_false]
          exact iff_false_intro nofun
    · cases fixed <;> simp only [typedArrayLayout,Layout,Nat.lt_of_not_ge fit,fit,false_and,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      · exact iff_false_intro nofun
      · split <;> exact iff_false_intro nofun

def requested (r : Realm) (len : Value) : Program (Option Nat) := do
  if len = .undefined then return none
  return some (← interpret (toIndex r.options len))

def finishView (a : PendingTypedArray) (b : ObjectId) (off : Nat)
    (fixed : Bool) (request : Option Nat) : Program Unit := do
  if (← bufferSlots b).detached then return ← .raise .typeError
  let cap ← arrayBufferByteLength b .sc
  let view ← Program.fromResult (typedArrayLayout b a.element fixed cap off request)
  attachTypedArray a.obj view

theorem buffer_source (r : Realm) (a : PendingTypedArray) (b : ObjectId) (offset len : Value) :
    initializeTypedArrayFromArrayBuffer r a b offset len = (do
      let off ← interpret (toIndex r.options offset)
      if off % a.element.size ≠ 0 then return ← .raise .rangeError
      let fixed := (← bufferSlots b).fixed
      finishView a b off fixed (← requested r len)) := by
  simp only [initializeTypedArrayFromArrayBuffer,requested,finishView,Bind.bind]
  apply congrArg (Program.bind (interpret (toIndex r.options offset)))
  funext off
  split
  · rfl
  apply congrArg (Program.bind (bufferSlots b))
  funext slots
  split
  · rfl
  · rw [Program.bind_assoc]

def Length (δ : Dispatch) (r : Realm) (v : Value) (h f : Heap) (request : Option Nat) : Prop :=
  if v = .undefined then f = h ∧ request = none
  else ∃ n, Runs δ h (interpret (toIndex r.options v)) f (.ok n) ∧ request = some n

theorem requested_iff :
    Runs δ h (requested r len) f (.ok request) ↔ Length δ r len h f request := by
  unfold requested Length
  split
  · exact ⟨fun run => by cases run; exact ⟨rfl,rfl⟩,fun ⟨rfl,rfl⟩ => .done⟩
  constructor
  · intro run
    obtain ⟨_,_,idx,last⟩ := normal run
    cases last
    exact ⟨_,idx,rfl⟩
  · rintro ⟨_,idx,rfl⟩
    exact Runs.bind_normal idx .done

def Viewed (δ : Dispatch) (a : PendingTypedArray) (b : ObjectId)
    (off : Nat) (fixed : Bool) (request : Option Nat) (h f : Heap) :=
  ∃ m slots last cap view cell, Runs δ h (bufferSlots b) m (.ok slots) ∧
    slots.detached = false ∧ Runs δ m (arrayBufferByteLength b .sc) last (.ok cap) ∧
    Layout b a.element fixed cap off request view ∧ last.objects a.obj = some cell ∧
    f = last.set a.obj (cell.attachView view)

theorem finish_iff (aligned : off % a.element.size = 0) :
    Runs δ h (finishView a b off fixed request) f (.ok ()) ↔ Viewed δ a b off fixed request h f := by
  unfold finishView
  constructor
  · intro run
    obtain ⟨_,s,read,rest⟩ := normal run
    cases live : s.detached <;> rw [live] at rest
    case true => cases rest
    obtain ⟨_,cap,measure,rest⟩ := normal rest
    obtain ⟨_,_,layout,attached⟩ := normal rest
    cases result : typedArrayLayout b a.element fixed cap off request <;> rw [result] at layout <;>
      cases layout
    obtain ⟨_,found,last⟩ := attach_iff.mp attached
    exact ⟨_,_,_,_,_,_,read,live,measure,(layout_iff aligned).mp result,found,last⟩
  · rintro ⟨_,_,_,_,_,_,read,live,measure,layout,found,last⟩
    apply Runs.bind_normal read
    rw [live]
    apply Runs.bind_normal measure
    rw [(layout_iff aligned).mpr layout]
    exact attach_iff.mpr ⟨_,found,last⟩

def FromBuffer (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (b : ObjectId)
    (offset len : Value) (h f : Heap) :=
  ∃ m off after slots last request,
    Runs δ h (interpret (toIndex r.options offset)) m (.ok off) ∧ off % a.element.size = 0 ∧
    Runs δ m (bufferSlots b) after (.ok slots) ∧ Length δ r len after last request ∧
    Viewed δ a b off slots.fixed request last f

theorem buffer_iff :
    Runs δ h (initializeTypedArrayFromArrayBuffer r a b offset len) f (.ok ()) ↔
      FromBuffer δ r a b offset len h f := by
  rw [buffer_source]
  constructor
  · intro run
    obtain ⟨_,off,idx,tail⟩ := normal run
    by_cases aligned : off % a.element.size = 0
    · rw [ite_eq_right (show ¬off % a.element.size ≠ 0 from fun miss => miss aligned)] at tail
      obtain ⟨_,_,read,tail⟩ := normal tail
      obtain ⟨_,_,length,finish⟩ := normal tail
      exact ⟨_,_,_,_,_,_,idx,aligned,read,requested_iff.mp length,(finish_iff aligned).mp finish⟩
    · rw [ite_eq_left aligned] at tail
      cases tail
  · rintro ⟨_,off,_,_,_,_,idx,aligned,read,length,finish⟩
    apply Runs.bind_normal idx
    rw [ite_eq_right (show ¬off % a.element.size ≠ 0 from fun miss => miss aligned)]
    exact Runs.bind_normal read (Runs.bind_normal (requested_iff.mpr length)
      ((finish_iff aligned).mpr finish))

theorem misaligned (idx : Runs δ h (interpret (toIndex r.options offset)) m (.ok off))
    (bad : off % a.element.size ≠ 0) :
    Runs δ h (initializeTypedArrayFromArrayBuffer r a b offset len) m (.error (.fault .rangeError)) := by
  rw [buffer_source]
  apply Runs.bind_normal idx
  rw [ite_eq_left bad]
  exact .done

theorem detached {after last : Heap} {slots current : BufferSlots}
    (idx : Runs δ h (interpret (toIndex r.options offset)) m (.ok off))
    (aligned : off % a.element.size = 0)
    (initial : Runs δ m (bufferSlots b) after (.ok slots))
    (length : Length δ r len after f request)
    (read : Runs δ f (bufferSlots b) last (.ok current)) (gone : current.detached = true) :
    Runs δ h (initializeTypedArrayFromArrayBuffer r a b offset len) last (.error (.fault .typeError)) := by
  rw [buffer_source]
  apply Runs.bind_normal idx
  rw [ite_eq_right (show ¬off % a.element.size ≠ 0 from fun miss => miss aligned)]
  apply Runs.bind_normal initial
  apply Runs.bind_normal (requested_iff.mpr length)
  unfold finishView
  apply Runs.bind_normal read
  rw [gone]
  exact .done

end Ecma262.Runtime.TypedConstructors
