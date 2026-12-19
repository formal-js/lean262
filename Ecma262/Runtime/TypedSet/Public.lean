module

public import Ecma262.Runtime.TypedSet.Algorithms

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit
open TypedIndex (slots run_slots)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {r initial : Realm} {h f : Heap} {dst src : ObjectId}
  {offset source recv : Value} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy}

/-- None is positive infinity. Negative infinity is rejected here,
before source classification, unlike positive infinity. -/
def start : Extended → Effect (Option Nat)
  | .inf true => ReferenceRecords.failure .rangeError
  | .inf false => success none
  | .finite z => if z < 0 then ReferenceRecords.failure .rangeError else success (some z.toNat)

theorem run_start (n : Extended) : run δ (TypedFn.targetOffset n) = start n := by
  cases n with
  | inf sign => cases sign <;> first | exact run_done _ | exact run_raise _
  | finite z => simp only [TypedFn.targetOffset,start,run_if,run_done,run_raise]

def sourceOps (δ : Dispatch) (r : Realm) (dst : ObjectId) (off : Option Nat) (source : Value) :
    Effect Unit :=
  match source with
  | .object o => followed (objectSlot o) fun c =>
    if c.typedArray.isSome then typed δ r dst off o else arrayLike δ r dst off source
  | _ => arrayLike δ r dst off source

def algorithm (δ : Dispatch) (r : Realm) (recv source offset : Value) : Effect Value :=
  match recv with
  | .object dst =>
    followed (slots dst) fun _ =>
    followed (coercion δ (toIntegerOrInfinity r.options offset)) fun n =>
    followed (start n) fun off =>
    followed (sourceOps δ r dst off source) fun _ => success .undefined
  | _ => ReferenceRecords.failure .typeError

private def afterOffset (r : Realm) (dst : ObjectId) (off : Option Nat) (source : Value) :
    Program Value := do
  if let .object src := source then
    if (← read src).typedArray.isSome then
      TypedFn.setFromTypedArray r dst off src
      return .undefined
  TypedFn.setFromArrayLike r dst off source
  return .undefined

private theorem run_after (off : Option Nat) :
    run δ (afterOffset r dst off source) =
      followed (sourceOps δ r dst off source) fun _ => success .undefined := by
  cases source <;>
    simp only [afterOffset,sourceOps,Bind.bind,pure,run_bind,run_read,run_typed,run_arrayLike,
      run_if,followed_assoc,run_done]
  apply congrArg (followed _)
  funext c
  split <;> rfl

theorem run_set :
    run δ (TypedFn.set r recv source offset) = algorithm δ r recv source offset := by
  cases recv <;> try exact run_raise _
  rename_i dst
  change run δ (Program.bind (typedArraySlots dst) (fun _ =>
    Program.bind (interpret (toIntegerOrInfinity r.options offset)) (fun n =>
      Program.bind (TypedFn.targetOffset n) (fun start => afterOffset r dst start source)))) = _
  simp only [run_bind,run_slots,run_coercion,run_start,run_after,algorithm]

theorem body (args : List Value) :
    run δ (typedMethod r .set recv args) =
      algorithm δ r recv (argument args 0) (argument args 1) := run_set

/-- Own descriptor, lookup, call and context restoration through the
installed %TypedArray%.prototype.set, for successes and abrupt exits. -/
theorem public_iff (installed : TypedConstructors.Abstract r h) (recv : Value) (args : List Value) :
    ∃ fn, TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn ∧
      ∀ final out,
        Runs (ecmaDispatch initial opts host policy) h (TypedPublic.publicCall r (lit "set") recv args)
          final out ↔
        ArrayPublic.observe r fn (algorithm (ecmaDispatch initial opts host policy)
          r recv (argument args 0) (argument args 1)) h final out :=
  TypedPublic.all_methods installed (by decide) (body args)

theorem normal {v : Value} (ran : algorithm δ r recv source offset h f (.ok v)) :
    v = .undefined := by
  cases recv <;> try exact (nomatch ran.2)
  obtain ⟨_,_,_,go⟩ := followed_ok.mp ran
  obtain ⟨_,_,_,go⟩ := followed_ok.mp go
  obtain ⟨_,_,_,go⟩ := followed_ok.mp go
  obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp go
  exact Except.ok.inj eq

end Ecma262.Runtime.TypedSet
