module

public import Ecma262.Runtime.ArraySearch.Order
public import Ecma262.Runtime.DestructuringAudit.Fresh.Definition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySearch
open ReferenceRecords
open OperatorsAudit (coercion run_coercion followed_assoc)
open NumberAudit (count)
open Flatten (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {z : Extended}
local notation "dispatch" => ecmaDispatch initial opts host policy

open DestructuringAudit (define run_define)

def pick (δ : Dispatch) (o : ObjectId) (len : Nat) (z : Extended) :=
  match ArrayFn.inRange len z with
  | none => success Value.undefined
  | some i => followed (keyAt i) fun k => method δ o (.get k (.object o))

theorem getAt :
    run δ (ArrayFn.getAt r recv arg) =
      followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
      followed (normalize δ r arg len) (pick δ o len) := by
  simp only [ArrayFn.getAt,Bind.bind,pure,run_bind,ArrayPublic.run_receiver]
  congr 1
  funext pair
  obtain ⟨obj,n⟩ := pair
  simp only [run_absolute]
  congr 1
  funext p
  cases eq : ArrayFn.inRange n p <;>
    simp only [pick,eq,run_done,run_bind,get,run_invoke,run_key]

def source (δ : Dispatch) (o : ObjectId) (pos : Nat) (value : Value) (i : Nat) (k : Key) :=
  if i = pos then success value else method δ o (.get k (.object o))

def write (δ : Dispatch) (o target : ObjectId) (pos : Nat) (value : Value) (i : Nat) :=
  followed (keyAt i) fun k =>
    followed (source δ o pos value i k) fun v => define δ target k v

/-- Dense copies. There is no HasProperty test. The selected position
is a write only, so an accessor on that position cannot be invoked. -/
def copy (δ : Dispatch) (o target : ObjectId) (pos : Nat) (value : Value) :
    List Nat → Effect Value
  | [] => success (.object target)
  | i :: rest => followed (write δ o target pos value i) fun _ => copy δ o target pos value rest

private def loop (o target : ObjectId) (pos : Nat) (value : Value) (indices : List Nat) :
    Program Value := do
  for i in indices do
    let k ← indexKey i
    let v ← if i = pos then pure value else get o k
    createDataPropertyOrThrow target k v
  return .object target

private theorem loop_effect (indices : List Nat) :
    run δ (loop o target pos value indices) = copy δ o target pos value indices := by
  induction indices with
  | nil =>
    simp only [loop,List.forIn_nil,Bind.bind,pure,run_bind,run_done,followed_success,copy]
  | cons i rest ih =>
    simp only [loop,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,get,run_bind,run_key,
      copy,write,source,followed_assoc]
    apply congrArg (followed _)
    funext k
    split
    · simp only [run_bind,run_done,followed_success,run_define,followed_assoc]
      apply congrArg (followed _)
      funext u
      simpa only [loop,Bind.bind,pure,run_bind,get,run_done] using ih
    · simp only [run_bind,run_done,followed_success,run_invoke,run_define,followed_assoc]
      apply congrArg (followed _)
      funext v
      apply congrArg (followed _)
      funext u
      simpa only [loop,Bind.bind,pure,run_bind,get,run_done] using ih

def replace (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat) (value : Value) (z : Extended) :=
  match ArrayFn.inRange len z with
  | none => failure .rangeError
  | some pos =>
    if len < 2^32 then
      followed (allocate (ArrayInstances.initial r len)) fun target =>
        copy δ o target pos value (ascending len 0)
    else failure .rangeError

theorem replaceAt :
    run δ (ArrayFn.replaceAt r recv arg value) =
      followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
      followed (normalize δ r arg len) (replace δ r o len value) := by
  simp only [ArrayFn.replaceAt,Bind.bind,pure,run_bind,ArrayPublic.run_receiver]
  congr 1
  funext pair
  obtain ⟨obj,n⟩ := pair
  simp only [run_absolute]
  congr 1
  funext p
  unfold replace
  cases eq : ArrayFn.inRange n p with
  | none => exact run_raise _
  | some j =>
    have fresh : run δ (arrayCreate r n) =
        if n < 2^32 then allocate (ArrayInstances.initial r n) else failure .rangeError := by
      funext a b q
      apply propext
      rw [run,ArrayInstances.create_iff]
      split <;> rfl
    simp only [run_bind,fresh,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    split
    · apply congrArg (followed _)
      funext a
      rw [← run_bind]
      exact loop_effect (o := obj) (target := a) (pos := j) (value := value) _
    · exact followed_failure ..

theorem replace_ok :
    replace δ r o len value z h final (.ok v) ↔
      ∃ (pos : Nat) (target : ObjectId), z = .finite pos ∧ pos < len ∧ len < 2^32 ∧ h.objects target = none ∧
        copy δ o target pos value (ascending len 0)
          (h.set target (ArrayInstances.initial r len)) final (.ok v) := by
  constructor
  · unfold replace
    cases chosen : ArrayFn.inRange len z
    · rintro ⟨_,eq⟩; contradiction
    simp only
    split
    · rename_i small
      rw [followed_ok]
      rintro ⟨_,_,⟨_,fresh,rfl,eq⟩,go⟩
      cases eq
      exact ⟨_,_,(select_iff.mp chosen).1,(select_iff.mp chosen).2,small,fresh,go⟩
    · rintro ⟨_,eq⟩; contradiction
  · rintro ⟨j,t,eq,valid,small,fresh,go⟩
    simp only [replace,select_iff.mpr ⟨eq,valid⟩,ite_eq_left small]
    exact .inl ⟨_,_,⟨t,fresh,rfl,rfl⟩,go⟩

theorem copy_result {indices : List Nat}
    (go : copy δ o target pos value indices h final (.ok v)) : v = .object target := by
  induction indices generalizing h with
  | nil => exact Except.ok.inj go.2
  | cons j rest ih =>
    obtain ⟨_,_,_,tail⟩ := followed_ok.mp go
    exact ih tail

theorem range_error (bad : (¬∃ j : Nat, z = .finite j ∧ j < len) ∨ 2^32 ≤ len) :
    replace δ r o len value z = failure .rangeError := by
  unfold replace
  cases pos : ArrayFn.inRange len z
  · rfl
  rename_i j
  exact ite_eq_right (fun lt => bad.elim (fun no => no ⟨j,select_iff.mp pos⟩) (Nat.not_le.mpr lt))

end Ecma262.Runtime.ArraySearch
