module

public import Ecma262.Runtime.TypedCallbacks.Visit

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArrayCallbacks (check run_check)
abbrev Operation := ArrayCallbacks.Method
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
variable {op : Operation}

def code : Operation → TypedMethod
  | .every => .every
  | .some => .some
  | .forEach => .forEach
  | .map => .map
  | .filter => .filter

def prepare (r : Realm) (o : ObjectId) (len : Nat) : Operation → Program Mode
  | .every => .done (.test true)
  | .some => .done (.test false)
  | .forEach => .done .each
  | .map => do return .map (← typedArraySpeciesCreate r o [ArrayFn.number len])
  | .filter => .done .filter

def body (r : Realm) (op : Operation) (recv cb thisArg : Value) : Program Value := do
  let w ← validateTypedArray recv .sc
  ArrayFn.checkCallback cb
  let mode ← prepare r w.obj w.length op
  loop ⟨r,w.obj,cb,thisArg,mode⟩ 0 w.length []

theorem algorithm :
    typedMethod r (code op) recv args = body r op recv (argument args 0) (argument args 1) := by
  cases op <;>
    simp only [code,typedMethod,body,TypedFn.quantify,TypedFn.forEach,TypedFn.map,
      TypedFn.filter,prepare,Bind.bind,Program.bind_assoc,Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] <;> rfl

def resultMode (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat) : Operation → Effect Mode
  | .every => success (.test true)
  | .some => success (.test false)
  | .forEach => success .each
  | .map => followed (species δ r o len) fun t => success (.map t)
  | .filter => success .filter

theorem run_prepare :
    run δ (prepare r o len op) = resultMode δ r o len op := by
  cases op <;> simp only [prepare,resultMode,Bind.bind,pure,run_bind,run_done,species,ArrayFn.number]

/-- A single sequentially consistent witness snapshots the original
length. Check callability even for length zero and before executing any
species constructor. Only map consults species before the scan. -/
def effect (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value) : Effect Value :=
  followed (run δ (validateTypedArray recv .sc)) fun w =>
  followed (check (argument args 0)) fun _ =>
  followed (resultMode δ r w.obj w.length op) fun mode =>
    scan δ ⟨r,w.obj,argument args 0,argument args 1,mode⟩ 0 w.length []

theorem run_method :
    run δ (typedMethod r (code op) recv args) = effect δ r op recv args := by
  simp only [algorithm,body,Bind.bind,run_bind,run_check,run_prepare,effect,run_loop]

theorem listed (op : Operation) : (op.label,1,code op) ∈ typedMethods := by
  cases op <;> decide +kernel

local notation "dispatch" => ecmaDispatch caller opts host policy

theorem observed (ins : Abstract r h) (link : Link r h op.label 1 (.typedMethod (code op)) fn) :
    Runs dispatch h (publicCall r op.label recv args) final out ↔
      ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  TypedPublic.observed ins link run_method

theorem installed (ins : Abstract r h) (op : Operation) (recv : Value) (args : List Value) :
    ∃ fn, Link r h op.label 1 (.typedMethod (code op)) fn ∧
      ∀ final out, Runs dispatch h (publicCall r op.label recv args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  TypedPublic.all_methods ins (listed op) run_method

end Ecma262.Runtime.TypedCallbacks
