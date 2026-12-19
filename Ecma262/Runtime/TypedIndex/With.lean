module

public import Ecma262.Runtime.TypedIndex.Scan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy


variable {num : Numeric} {indices : List Nat}

def pick (δ : Dispatch) (w : TypedWitness) (z : Extended) :=
  match ArrayFn.inRange w.length z with
  | none => success Value.undefined
  | some i => getElement δ w.obj (Number.ofInt i)

theorem getAt :
    run δ (TypedFn.getAt r recv arg) =
      followed (validate δ recv) fun w =>
      followed (ArraySearch.normalize δ r arg w.length) (pick δ w) := by
  simp only [TypedFn.getAt,Bind.bind,pure,run_bind,run_validate,ArraySearch.run_absolute]
  congr 1; funext w; congr 1; funext p
  cases eq : ArrayFn.inRange w.length p <;>
    simp only [pick,eq,run_done,TypedFn.getElement,run_get]

def source (δ : Dispatch) (o : ObjectId) (z : Extended) (num : Numeric) (i : Nat) :=
  if z = .finite i then success (typedValue num) else getElement δ o (Number.ofInt i)

def write (δ : Dispatch) (r : Realm) (o target : ObjectId) (z : Extended) (num : Numeric) (i : Nat) :=
  followed (source δ o z num i) fun v => setElement δ r target (Number.ofInt i) v

def copy (δ : Dispatch) (r : Realm) (o target : ObjectId) (z : Extended) (num : Numeric) :
    List Nat → Effect Value
  | [] => success (.object target)
  | i :: rest => followed (write δ r o target z num i) fun _ => copy δ r o target z num rest

private def loop (r : Realm) (o target : ObjectId) (z : Extended) (num : Numeric) (indices : List Nat) :
    Program Value := do
  for i in indices do
    let v ← if z = .finite i then pure (typedValue num) else TypedFn.getElement o i
    TypedFn.setElement r target i v
  return .object target

private theorem loop_effect (indices : List Nat) :
    run δ (loop r o target z num indices) = copy δ r o target z num indices := by
  induction indices with
  | nil =>
    simp only [loop,List.forIn_nil,Bind.bind,pure,run_bind,run_done,followed_success,copy]
  | cons i rest ih =>
    simp only [loop,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,TypedFn.getElement,
      TypedFn.setElement,run_bind,copy,write,source,followed_assoc]
    split
    · simp only [run_bind,run_done,followed_success,run_set,followed_assoc]
      apply congrArg (followed _)
      funext u
      simpa only [loop,TypedFn.getElement,TypedFn.setElement,Bind.bind,pure,run_bind,run_done] using ih
    · simp only [run_bind,run_done,followed_success,run_get,run_set,followed_assoc]
      apply congrArg (followed _)
      funext v
      apply congrArg (followed _)
      funext u
      simpa only [loop,TypedFn.getElement,TypedFn.setElement,Bind.bind,pure,run_bind,run_done] using ih

/-- The intrinsic constructor is chosen using the exemplar, without a
lookup of constructor or @@species on the receiver. -/
def sameType (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat) : Effect ObjectId :=
  followed (slots o) fun tv =>
  followed (run δ (construct (r.typedConstructor tv.element) [.number (.ofInt len)])) fun target =>
  followed (validate δ (.object target)) fun w =>
    if numericLess (.bigint w.length) (.number (.ofInt len)) == some true
      then failure .typeError else success target

theorem run_sameType :
    run δ (typedArrayCreateSameType r o len) = sameType δ r o len := by
  simp only [typedArrayCreateSameType,typedArrayCreateFromConstructor,sameType,Bind.bind,
    run_bind,run_slots,run_validate]
  congr 1; funext tv; congr 1; funext target; congr 1; funext w
  split
  · exact run_raise _
  · exact run_done _

/-- The validity test sees both conversions' effects. If the source grew
and the chosen position lies outside the snapshot, it passes the test
but the copy never writes the replacement. -/
def replace (δ : Dispatch) (r : Realm) (w : TypedWitness) (value : Value) (z : Extended) :=
  followed (convert δ r w.view.element value) fun num =>
  followed (valid δ w.obj (TypedFn.absoluteNumber z)) fun yes =>
    if yes then followed (sameType δ r w.obj w.length) fun target =>
      copy δ r w.obj target z num (List.range' 0 w.length)
    else failure .rangeError

theorem replaceAt :
    run δ (TypedFn.replaceAt r recv arg value) =
      followed (validate δ recv) fun w =>
      followed (ArraySearch.normalize δ r arg w.length) (replace δ r w value) := by
  simp only [TypedFn.replaceAt,Bind.bind,pure,run_bind,run_validate,ArraySearch.run_absolute,
    run_convert,run_valid]
  congr 1; funext w; congr 1; funext p; congr 1; funext num; congr 1; funext yes
  split
  · simp only [run_bind,run_sameType,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    apply congrArg (followed _)
    funext a
    rw [← run_bind]
    exact loop_effect (o := w.obj) (target := a) (z := p) (num := num) _
  · exact run_raise _

theorem copy_result
    (go : copy δ r o target z num indices h final (.ok v)) : v = .object target := by
  induction indices generalizing h with
  | nil => exact Except.ok.inj go.2
  | cons j rest ih =>
    obtain ⟨_,_,_,tail⟩ := followed_ok.mp go
    exact ih tail

theorem replacement :
    write δ r o target (.finite i) num i =
      setElement δ r target (Number.ofInt i) (typedValue num) := by
  simp [write,source,followed_success]

theorem grew {pos : Nat} {other : Numeric} (newIndex : len ≤ pos) :
    copy δ r o target (.finite pos) num (List.range' 0 len) =
      copy δ r o target (.finite pos) other (List.range' 0 len) := by
  suffices ∀ is : List Nat, (∀ j ∈ is, j < pos) →
      copy δ r o target (.finite pos) num is = copy δ r o target (.finite pos) other is by
    apply this
    intro j hj
    have := List.mem_range'.mp hj
    omega
  intro is hi
  induction is with
  | nil => rfl
  | cons j rest ih =>
    have ne : pos ≠ j := Nat.ne_of_gt (hi j (.head _))
    simp only [copy,write,source,Extended.finite.injEq,Int.ofNat_inj,ne,ite_false,
      ih (fun k h => hi k (.tail _ h))]

end Ecma262.Runtime.TypedIndex
