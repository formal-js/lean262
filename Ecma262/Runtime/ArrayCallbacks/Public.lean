module

public import Ecma262.Runtime.ArrayPublic.Species
public import Ecma262.Runtime.ArrayCallbacks.Scan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

open OperatorsAudit (followed_assoc)
open Flatten (Installed Link publicCall)
open ArrayPublic (observe)
variable {op : Method}

def prepare (r : Realm) (o : ObjectId) (len : Nat) : Method → Program Mode
  | .every => .done (.test true)
  | .some => .done (.test false)
  | .forEach => .done .each
  | .map => do return .map (← arraySpeciesCreate r o len)
  | .filter => do return .filter (← arraySpeciesCreate r o 0)

def body (r : Realm) (op : Method) (recv cb thisArg : Value) : Program Value := do
  let (obj,len) ← ArrayFn.receiver r recv
  ArrayFn.checkCallback cb
  let mode ← prepare r obj len op
  loop ⟨r,obj,cb,thisArg,mode⟩ 0 len 0

theorem algorithm :
    arrayMethod r op.op recv args = body r op recv (argument args 0) (argument args 1) := by
  cases op <;>
    simp only [Method.op,arrayMethod,body,ArrayFn.quantify,ArrayFn.forEach,ArrayFn.map,
      ArrayFn.filter,prepare,Bind.bind,Program.bind_assoc,Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] <;> rfl

/-- The effect of testing callability, performed before consulting any
constructor or species. Even an empty source requires a callable argument. -/
def check (cb : Value) : Effect Unit :=
  followed (slot Cell.callable cb) fun yes =>
    if yes then success () else ReferenceRecords.failure .typeError

theorem run_check : run δ (ArrayFn.checkCallback cb) = check cb := by
  simp only [ArrayFn.checkCallback,Bind.bind,run_bind,run_callable,check]
  apply congrArg (followed _)
  funext yes
  cases yes <;> first | exact run_done _ | exact run_raise _

def resultMode (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat) : Method → Effect Mode
  | .every => success (.test true)
  | .some => success (.test false)
  | .forEach => success .each
  | .map => followed (ArrayPublic.species δ r o len) fun t => success (.map t)
  | .filter => followed (ArrayPublic.species δ r o 0) fun t => success (.filter t)

theorem run_prepare :
    run δ (prepare r o len op) = resultMode δ r o len op := by
  cases op <;> simp only [prepare,resultMode,Bind.bind,pure,run_bind,run_done,ArrayPublic.run_species]

def effect (δ : Dispatch) (r : Realm) (op : Method) (recv : Value) (args : List Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (obj,len) =>
  followed (check (argument args 0)) fun _ =>
  followed (resultMode δ r obj len op) fun mode =>
  scan δ ⟨r,obj,argument args 0,argument args 1,mode⟩ 0 len 0

theorem run_method :
    run δ (arrayMethod r op.op recv args) = effect δ r op recv args := by
  simp only [algorithm,body,Bind.bind,run_bind,ArrayPublic.run_receiver,run_check,run_prepare,effect]
  apply Ecma262.Runtime.ReferenceRecords.followed_congr
  rintro ⟨obj,len⟩ h mid init
  have bound := ArrayPublic.bound init
  apply congrArg (followed _)
  funext u
  apply congrArg (followed _)
  funext mode
  exact run_loop (by omega) (by omega)

theorem listed (op : Method) : (op.label,1,op.op) ∈ arrayMethods := by
  cases op <;> decide +kernel

local notation "dispatch" => ecmaDispatch caller opts host policy

theorem observed_iff (ins : Installed r h) (link : Link r h op.label 1 (.array op.op) fn) :
    Runs dispatch h (publicCall r op.label recv args) final out ↔
      observe r fn (effect dispatch r op recv args) h final out :=
  ArrayPublic.method ins link run_method

theorem installed (ins : Installed r h) (op : Method) (recv : Value) (args : List Value) :
    ∃ fn, Link r h op.label 1 (.array op.op) fn ∧
      ∀ final out, Runs dispatch h (publicCall r op.label recv args) final out ↔
        observe r fn (effect dispatch r op recv args) h final out :=
  ArrayPublic.all_methods ins (listed op) run_method

end Ecma262.Runtime.ArrayCallbacks
