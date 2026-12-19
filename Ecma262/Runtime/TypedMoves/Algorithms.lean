module

public import Ecma262.Runtime.TypedMoves.Bounds
public import Ecma262.Runtime.TypedIndex.Validation

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords OperatorsAudit TypedIndex
open ArrayMoves (clamped finishAt run_clamped run_finish backward span span_nat yielding)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def exchange (δ : Dispatch) (r : Realm) (w : TypedWitness) (i : Nat) : Effect Unit :=
  let lower := Number.ofInt i
  let upper := Number.ofInt (w.length - i - 1 : Nat)
  followed (getElement δ w.obj lower) fun x =>
  followed (getElement δ w.obj upper) fun y =>
  followed (setElement δ r w.obj lower y) fun _ =>
    setElement δ r w.obj upper x

def reverse (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (validate δ recv) fun w =>
  followed (walk (exchange δ r w) 0 (w.length / 2)) fun _ => success recv

/-- Use the intrinsic constructor for [[TypedArrayName]]. There is no
lookup of constructor or @@species on the source object. -/
def sameType (δ : Dispatch) (r : Realm) (exemplar : ObjectId) (n : Nat) : Effect ObjectId :=
  followed (slots exemplar) fun view =>
    let ctor := r.typedConstructor view.element
    let len := Number.ofInt n
    followed (method δ ctor (.construct [.number len] ctor)) fun target =>
    followed (validate δ (.object target)) fun w =>
      if numericLess (.bigint w.length) (.number len) == some true then failure .typeError
      else success target

def duplicate (δ : Dispatch) (r : Realm) (w : TypedWitness) (a : ObjectId) (i : Nat) : Effect Unit :=
  followed (getElement δ w.obj (.ofInt (w.length - i - 1 : Nat))) fun x =>
    setElement δ r a (.ofInt i) x

def toReversed (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (validate δ recv) fun w =>
  followed (sameType δ r w.obj w.length) fun result =>
  followed (walk (duplicate δ r w result) 0 w.length) fun _ => success (.object result)

def place (δ : Dispatch) (r : Realm) (o : ObjectId) (v : Numeric) (i : Nat) : Effect Unit :=
  setElement δ r o (.ofInt i) (typedValue v)

/-- The one potentially user-defined value conversion occurs before
either bound conversion. Recheck even if first already exceeds last. -/
def fill (δ : Dispatch) (r : Realm) (recv value start stop : Value) : Effect Value :=
  followed (validate δ recv) fun w =>
  followed (convert δ r w.view.element value) fun v =>
  followed (clamped δ r start w.length) fun first =>
  followed (finishAt δ r stop w.length) fun last =>
  followed (bounds δ w.obj) fun after =>
  followed (walk (place δ r w.obj v) first (min last after.length - first)) fun _ =>
    success recv

def copyRange (δ : Dispatch) (v : TypedArraySlots) (count len src dst : Nat) : Effect Unit :=
  let first := typedPosition v src
  let dest := typedPosition v dst
  let n := bytes v count len src dst
  walk (byteAt δ v.buffer v.buffer first dest n (backward first dest n)) 0 n

def copyRest (δ : Dispatch) (recv : Value) (w : TypedWitness) (src dst last : Nat) :
    Effect Value :=
  let count := (span w.length src dst last).toNat
  if count > 0 then
    followed (bounds δ w.obj) fun after =>
    followed (copyRange δ w.view count after.length src dst) fun _ => success recv
  else success recv

def copyWithin (δ : Dispatch) (r : Realm) (recv target start stop : Value) : Effect Value :=
  followed (validate δ recv) fun w =>
  followed (clamped δ r target w.length) fun dst =>
  followed (clamped δ r start w.length) fun src =>
  followed (finishAt δ r stop w.length) fun last =>
    copyRest δ recv w src dst last

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {n : Nat}
  {recv value start stop target : Value}

theorem reverse_eq : run δ (TypedFn.reverse r recv) = reverse δ r recv := by
  simp only [TypedFn.reverse,reverse,Bind.bind,run_bind,run_validate,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  apply congrArg (followed _)
  funext w
  rw [← run_bind]
  apply run_walk
  intro i
  simp only [TypedFn.getElement,TypedFn.setElement,exchange,yielding,
    run_bind,TypedIndex.run_get,run_set,pure,run_done,followed_assoc]

theorem sameType_eq : run δ (typedArrayCreateSameType r o n) = sameType δ r o n := by
  simp only [typedArrayCreateSameType,typedArrayCreateFromConstructor,sameType,
    Bind.bind,run_bind,run_validate,run_slots,construct,run_invoke,Option.getD_none]
  apply congrArg (followed _)
  funext view
  apply congrArg (followed _)
  funext a
  apply congrArg (followed _)
  funext w
  split
  · exact run_raise _
  · exact run_done _

theorem toReversed_eq : run δ (TypedFn.toReversed r recv) = toReversed δ r recv := by
  simp only [TypedFn.toReversed,toReversed,Bind.bind,run_bind,run_validate,sameType_eq,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  apply congrArg (followed _)
  funext w
  apply congrArg (followed _)
  funext a
  rw [← run_bind]
  apply run_walk
  intro i
  simp only [TypedFn.getElement,TypedFn.setElement,duplicate,yielding,
    run_bind,TypedIndex.run_get,run_set,pure,run_done,followed_assoc]

theorem fill_eq : run δ (TypedFn.fill r recv value start stop) = fill δ r recv value start stop := by
  simp only [TypedFn.fill,fill,Bind.bind,run_bind,run_validate,run_convert,run_clamped,
    run_finish,run_bounds,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.add_sub_cancel,Nat.div_one]
  repeat' (apply congrArg (followed _); funext _)
  rw [← run_bind]
  apply run_walk
  intro i
  simp only [TypedFn.setElement,place,yielding,run_bind,run_set,pure,run_done]

theorem copyWithin_eq :
    run δ (TypedFn.copyWithin r recv target start stop) = copyWithin δ r recv target start stop := by
  simp only [TypedFn.copyWithin,copyWithin,copyRest,copyRange,backward,span_nat,bytes,
    retained_nat,Bind.bind,pure,run_bind,run_validate,run_clamped,run_finish,
    run_if,run_bounds,copy_bytes,run_done]

end Ecma262.Runtime.TypedMoves
