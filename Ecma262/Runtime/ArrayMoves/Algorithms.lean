module

public import Ecma262.Runtime.ArrayMoves.Arithmetic
public import Ecma262.Runtime.ArrayMoves.Series
public import Ecma262.Runtime.ArrayPublic.Receiver

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def copyAt (δ : Dispatch) (o : ObjectId) (src dst count i : Nat) : Effect Unit :=
  let k := offset src dst count i
  move δ o (src+k) (dst+k)

def copyWithin (δ : Dispatch) (r : Realm) (recv target start stop : Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
  followed (clamped δ r target len) fun dst =>
  followed (clamped δ r start len) fun src =>
  followed (finishAt δ r stop len) fun last =>
    let n := (span len src dst last).toNat
    series (copyAt δ o src dst n) o 0 n

def fill (δ : Dispatch) (r : Realm) (recv value start stop : Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
  followed (clamped δ r start len) fun first =>
  followed (finishAt δ r stop len) fun last =>
    series (fillAt δ o value) o first (last - first)

def reverse (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
    series (reverseAt δ o len) o 0 (len / 2)

def fresh (r : Realm) (len : Nat) : Effect ObjectId :=
  if len > 2^32-1 then failure .rangeError
  else allocate {base := arrayBase (some r.arrayProto) len, flavor := .array}

def toReversed (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
  followed (fresh r len) fun a =>
    series (cloneAt δ o a len) a 0 len

variable {δ : Dispatch} {r : Realm} {len : Nat} {recv target value start stop : Value}

theorem fresh_eq : run δ (arrayCreate r len) = fresh r len := by
  unfold fresh
  split
  next large =>
    simp only [arrayCreate,show len > 4294967295 from large,↓reduceIte,run_raise]
  next small =>
    simp only [arrayCreate,show ¬ len > 4294967295 from small,↓reduceIte]
    exact run_alloc _

theorem copyWithin_eq :
    run δ (ArrayFn.copyWithin r recv target start stop) = copyWithin δ r recv target start stop := by
  simp only [ArrayFn.copyWithin,copyWithin,Bind.bind,run_bind,ArrayPublic.run_receiver,
    run_clamped,run_finish,span_nat,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  congr 1
  funext pair
  obtain ⟨o,len⟩ := pair
  apply congrArg (followed _)
  funext dst
  apply congrArg (followed _)
  funext src
  apply congrArg (followed _)
  funext last
  rw [← run_bind]
  apply run_series
  intro i
  simp only [yielding,run_bind,move_eq,pure,run_done]
  rfl

theorem fill_eq :
    run δ (ArrayFn.fill r recv value start stop) = fill δ r recv value start stop := by
  simp only [ArrayFn.fill,fill,Bind.bind,run_bind,ArrayPublic.run_receiver,
    run_clamped,run_finish,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.add_sub_cancel,Nat.div_one]
  congr 1
  funext pair
  obtain ⟨o,len⟩ := pair
  apply congrArg (followed _)
  funext first
  apply congrArg (followed _)
  funext last
  rw [← run_bind]
  apply run_series
  intro i
  simp only [yielding,fillAt,run_bind,run_index,set_eq,pure,run_done,followed_assoc]

theorem reverse_eq : run δ (ArrayFn.reverse r recv) = reverse δ r recv := by
  simp only [ArrayFn.reverse,reverse,Bind.bind,run_bind,ArrayPublic.run_receiver,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  congr 1
  funext pair
  obtain ⟨o,len⟩ := pair
  rw [← run_bind]
  apply run_series
  intro i
  simp only [yielding,reverseAt,run_bind,run_index,read_eq,pure,followed_assoc]
  apply congrArg (followed _)
  funext upper
  apply congrArg (followed _)
  funext lower
  apply congrArg (followed _)
  funext lo
  apply congrArg (followed _)
  funext hi
  cases lo <;> cases hi <;>
    simp only [swap,run_bind,set_eq,deletePropertyOrThrow,check_eq,run_done,
      followed_assoc,followed_success]

theorem toReversed_eq : run δ (ArrayFn.toReversed r recv) = toReversed δ r recv := by
  simp only [ArrayFn.toReversed,toReversed,Bind.bind,run_bind,ArrayPublic.run_receiver,
    fresh_eq,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  congr 1
  funext pair
  obtain ⟨o,len⟩ := pair
  apply congrArg (followed _)
  funext a
  rw [← run_bind]
  apply run_series
  intro i
  simp only [yielding,cloneAt,run_bind,run_index,Runtime.get,run_invoke,pure,
    createDataPropertyOrThrow,createDataProperty,check_eq,run_done,followed_assoc]

end Ecma262.Runtime.ArrayMoves
