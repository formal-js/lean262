module

public import Ecma262.Runtime.ArrayFrom.Trace
public import Ecma262.Runtime.ArrayFrom.Indexed
public import Ecma262.Runtime.ProxyAudit.Revocation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArgumentAudit (iteratorFrom run_from syncMethod run_syncMethod)
open OperatorsAudit (followed_assoc)

private def consume (r : Realm) (ctor items mapper thisArg : Value) :
    Option ObjectId → Program Value
  | some fn => do
    let array ← arrayFromTarget r ctor none
    let it ← getIteratorFromMethod items fn
    arrayFromIterator r array it mapper thisArg
  | none => do
    let (obj,len) ← ArrayFn.receiver r items
    let array ← arrayFromTarget r ctor (some len)
    likeTail obj array mapper thisArg len 0 len

private def check (mapper : Value) : Program Unit := do
  unless mapper = .undefined do
    unless ← isCallable mapper do .raise .typeError

theorem program :
    arrayFrom r ctor items mapper thisArg =
      Program.bind (check mapper) (fun _ =>
        Program.bind (getMethod r items (.sym r.iteratorSymbol)) (consume r ctor items mapper thisArg)) := by
  have select :
      (do
        if let some method ← getMethod r items (.sym r.iteratorSymbol) then
          let array ← arrayFromTarget r ctor none
          let it ← getIteratorFromMethod items method
          return ← arrayFromIterator r array it mapper thisArg
        let source ← toObject r items
        let len ← lengthOfArrayLike r source
        let array ← arrayFromTarget r ctor (some len)
        likeTail source array mapper thisArg len 0 len) =
      Program.bind (getMethod r items (.sym r.iteratorSymbol)) (consume r ctor items mapper thisArg) := by
    apply congrArg (Program.bind _)
    funext got
    cases got
    · simp only [consume,ArrayFn.receiver,Bind.bind,Program.bind_assoc]; rfl
    · rfl
  rw [← select]
  simp only [arrayFrom,likeTail,check,Bind.bind,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  by_cases skip : mapper = .undefined
  · rw [ite_eq_left skip,ite_eq_left skip]
    rfl
  rw [ite_eq_right skip,ite_eq_right skip,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext yes
  cases yes <;> rfl

private theorem run_check : run δ (check mapper) = validate mapper := by
  simp only [check,validate,Bind.bind,pure,run_bind,run_if,run_callable,run_raise,run_done]

def source (δ : Dispatch) (r : Realm) (ctor items mapper thisArg : Value) :
    Option ObjectId → Effect Value
  | some fn =>
    followed (target δ r ctor none) fun t =>
    followed (iteratorFrom δ items fn) fun it =>
    iterable δ ⟨r,t,it,mapper,thisArg⟩
  | none =>
    followed (ArrayPublic.receiver δ r items) fun (o,len) =>
    followed (target δ r ctor (some len)) fun t =>
    like δ o t mapper thisArg len 0 len

private theorem run_consume (method : Option ObjectId) :
    run δ (consume r ctor items mapper thisArg method) =
      source δ r ctor items mapper thisArg method := by
  cases method
  · simp only [consume,source,Bind.bind,run_bind,ArrayPublic.run_receiver,run_target]
    funext h final out
    apply propext
    unfold followed
    apply or_congr_left
    refine exists_congr fun m => exists_congr fun pair => and_congr_right fun first => ?_
    obtain ⟨o,n⟩ := pair
    have small := ArrayPublic.bound first
    simp only [run_like (i := 0) (n := n) (by omega)]
  · simp only [consume,source,Bind.bind,run_bind,run_target,run_from,run_iterable]

def fromItems (δ : Dispatch) (r : Realm) (ctor items mapper thisArg : Value) : Effect Value :=
  followed (validate mapper) fun _ =>
  followed (syncMethod δ r items) (source δ r ctor items mapper thisArg)

theorem run_fromItems : run δ (arrayFrom r ctor items mapper thisArg) =
    fromItems δ r ctor items mapper thisArg := by
  simp only [program,fromItems,run_bind,run_check,run_syncMethod,run_consume]

def test (δ : Dispatch) : Value → Effect Bool
  | .object o => method δ o .isArray
  | _ => success false

theorem run_test : run δ (isArray v) = test δ v := by
  cases v <;> first | exact run_invoke _ _ | exact run_done _

def isArrayEffect (δ : Dispatch) (v : Value) : Effect Value :=
  followed (test δ v) fun b => success (.boolean b)

theorem run_isArray :
    run δ (do return Value.boolean (← isArray v)) = isArrayEffect δ v := by
  simp only [isArrayEffect,Bind.bind,pure,run_bind,run_done,run_test]

local notation "dispatch" => ecmaDispatch caller opts host policy

theorem Installed.fromItems (ins : Installed r h) (link : Link r h .fromItems fn) :
    Runs dispatch h (publicCall r (lit "from") ctor args) final out ↔
      ArrayPublic.observe r fn
        (ArrayFrom.fromItems dispatch r ctor (argument args 0) (argument args 1) (argument args 2))
        h final out := observed ins link run_fromItems

theorem Installed.ofItems (ins : Installed r h) (link : Link r h .ofItems fn) :
    Runs dispatch h (publicCall r (lit "of") ctor args) final out ↔
      ArrayPublic.observe r fn (ArrayFrom.ofItems dispatch r ctor args) h final out :=
  observed ins link run_of

theorem Installed.isArray (ins : Installed r h) (link : Link r h .isArray fn) :
    Runs dispatch h (publicCall r (lit "isArray") recv args) final out ↔
      ArrayPublic.observe r fn (isArrayEffect dispatch (argument args 0)) h final out :=
  observed ins link run_isArray

end Ecma262.Runtime.ArrayFrom
