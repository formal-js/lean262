module

public import Ecma262.Runtime.TypedCallbacks.Lists
public import Ecma262.Runtime.ArgumentAudit.Spread

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open TypedFn (setElement createLength)
open ArgumentAudit (iteratorFrom run_from syncMethod run_syncMethod Collect run_list
  expectObject run_object_required)
open ArrayFrom (mapped run_map)
open ArrayCallbacks (name run_name run_check)
variable {source : Value}

/-- The indexed fallback reads each position from the current heap
immediately before mapping. It never checks HasProperty. -/
def indexed (δ : Dispatch) (r : Realm) (o t : ObjectId) (cb thisArg : Value)
    (i n : Nat) : Effect Value :=
  match n with
  | 0 => success (.object t)
  | n+1 =>
    followed (name i) fun k =>
    followed (method δ o (.get k (.object o))) fun v =>
    followed (mapped δ cb thisArg v i) fun answer =>
    followed (store δ r t i answer) fun _ =>
    indexed δ r o t cb thisArg (i+1) n

def tail (r : Realm) (o t : ObjectId) (cb thisArg : Value) (i n : Nat) : Program Value := do
  for k in List.range' i n do
    let v ← get o (← indexKey k)
    setElement r t k (← arrayFromMap cb thisArg v k)
  return .object t

theorem tail_succ : tail r o t cb thisArg i (n+1) = (do
    let v ← get o (← indexKey i)
    setElement r t i (← arrayFromMap cb thisArg v i)
    tail r o t cb thisArg (i+1) n) := by
  simp only [tail,List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem run_tail (bound : i + n < 2^53) :
    run δ (tail r o t cb thisArg i n) = indexed δ r o t cb thisArg i n := by
  induction n generalizing i with
  | zero => exact run_done _
  | succ n ih =>
    rw [tail_succ,indexed]
    simp only [Bind.bind,run_bind,run_name (i := i) (by omega),get,run_invoke,run_map,store,
      setElement,ih (i := i+1) (by omega)]

/-- A present @@iterator is exhausted (including observable next, done,
value and abrupt behavior) *before* constructing or invoking a mapper.
The fallback reads the length, constructs, then reads elements. -/
def consume (δ : Dispatch) (r : Realm) (fn : ObjectId) (source cb thisArg : Value) :
    Option ObjectId → Effect Value
  | some method =>
    followed (iteratorFrom δ source method) fun iter =>
    followed (Collect δ r iter []) fun xs =>
    followed (create δ fn xs.length) fun target =>
    emit δ r target cb thisArg 0 xs
  | none =>
    followed (ArrayPublic.receiver δ r source) fun (obj,n) =>
    followed (create δ fn n) fun target =>
    indexed δ r obj target cb thisArg 0 n

def via (r : Realm) (fn : ObjectId) (source cb thisArg : Value) : Option ObjectId → Program Value
  | some method => do
    let iter ← getIteratorFromMethod source method
    let xs ← iter.toList r
    let target ← createLength fn xs.length
    mappedList r target cb thisArg 0 xs
  | none => do
    let (obj,n) ← ArrayFn.receiver r source
    let target ← createLength fn n
    tail r obj target cb thisArg 0 n

theorem run_via (method : Option ObjectId) :
    run δ (via r fn source cb thisArg method) =
      consume δ r fn source cb thisArg method := by
  cases method
  · simp only [via,consume,Bind.bind,run_bind,ArrayPublic.run_receiver]
    funext h final out
    apply propext
    unfold followed
    apply or_congr_left
    refine exists_congr fun m => exists_congr fun pair => and_congr_right fun first => ?_
    obtain ⟨obj,n⟩ := pair
    have small := ArrayPublic.bound first
    simp only [run_tail (i := 0) (n := n) (by omega)]
    rfl
  · simp only [via,consume,Bind.bind,run_bind,run_from,run_list,run_mapped]
    rfl

def constructor (recv : Value) : Effect ObjectId :=
  followed (slot Cell.constructor recv) fun yes =>
    if yes then expectObject recv else ReferenceRecords.failure .typeError

def check (cb : Value) : Effect Unit :=
  if cb = .undefined then success () else ArrayCallbacks.check cb

def fromSource (δ : Dispatch) (r : Realm) (recv source cb thisArg : Value) : Effect Value :=
  followed (constructor recv) fun fn =>
  followed (check cb) fun _ =>
  followed (syncMethod δ r source) (consume δ r fn source cb thisArg)

private def start (r : Realm) (fn : ObjectId) (source cb thisArg : Value) : Program Value := do
  unless cb = .undefined do ArrayFn.checkCallback cb
  Program.bind (getMethod r source (.sym r.iteratorSymbol)) (via r fn source cb thisArg)

theorem program : TypedFn.fromSource r recv source cb thisArg =
    Program.bind (isConstructor recv) (fun yes =>
      if yes then Program.bind (requireObject recv) (fun fn => start r fn source cb thisArg)
      else .raise .typeError) := by
  simp only [TypedFn.fromSource,start,Bind.bind,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  congr 1; funext yes; cases yes
  · rfl
  simp only [ite_true]
  congr 1; funext fn
  split
  case' isFalse => congr 1; funext u
  all_goals
    apply congrArg (Program.bind _)
    funext got
    cases got
    · simp only [via,ArrayFn.receiver,Bind.bind,Program.bind_assoc]; rfl
    · rfl

theorem run_fromSource : run δ (TypedFn.fromSource r recv source cb thisArg) =
    fromSource δ r recv source cb thisArg := by
  simp only [program,fromSource,constructor,run_bind,run_constructor,OperatorsAudit.followed_assoc]
  apply congrArg (followed _)
  funext yes
  cases yes
  · simp only [Bool.false_eq_true,ite_false,run_raise]
    funext h final out
    simp [followed,ReferenceRecords.failure,and_assoc]
  · simp only [ite_true,run_bind,run_object_required,start,Bind.bind,run_if,run_check,
      run_syncMethod,run_via,check]
    split <;> simp only [followed_success]

def ofItems (δ : Dispatch) (r : Realm) (recv : Value) (items : List Value) : Effect Value :=
  followed (constructor recv) fun fn =>
  followed (create δ fn items.length) fun target =>
  emit δ r target .undefined .undefined 0 items

theorem run_of : run δ (TypedFn.ofItems r recv args) = ofItems δ r recv args := by
  simp only [TypedFn.ofItems,ofItems,constructor,Bind.bind,run_bind,run_constructor,
    OperatorsAudit.followed_assoc]
  apply congrArg (followed _)
  funext yes
  cases yes
  · simp only [Bool.false_eq_true,ite_false]
    change run δ (.raise .typeError) = _
    rw [run_raise]
    funext h final out
    simp [followed,ReferenceRecords.failure,and_assoc]
  · simp only [ite_true,run_bind,run_object_required,run_write]
    rfl

end Ecma262.Runtime.TypedCallbacks
