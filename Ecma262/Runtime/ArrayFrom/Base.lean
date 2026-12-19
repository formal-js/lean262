module

public import Ecma262.Runtime.ArrayFrom.Installation
public import Ecma262.Runtime.ArrayPublic.Species
public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArgumentAudit (expectObject run_object_required)
variable {size : Option Nat}

/-- Iterable input supplies no arguments to a custom constructor. The
array-like case and Array.of supply exactly one length Number, even at
zero. Default creation uses the active realm and checks the 32-bit limit. -/
def target (δ : Dispatch) (r : Realm) (ctor : Value) (size : Option Nat) : Effect ObjectId :=
  followed (slot Cell.constructor ctor) fun yes =>
  if yes then
    followed (expectObject ctor) fun fn =>
      method δ fn (.construct (match size with
        | none => []
        | some n => [.number (.ofInt n)]) fn)
  else ArrayPublic.Species.ordinary r (size.getD 0)

theorem run_target :
    run δ (arrayFromTarget r ctor size) = target δ r ctor size := by
  cases size <;> simp only [arrayFromTarget,target,Bind.bind,run_bind,run_if,
    run_object_required,construct,run_invoke,run_constructor,ArrayPublic.Species.run_ordinary] <;> rfl

def mapped (δ : Dispatch) (mapper thisArg v : Value) (i : Nat) : Effect Value :=
  if mapper = .undefined then success v
  else dispatchCall δ mapper thisArg [v,.number (.ofInt i)]

theorem run_map :
    run δ (arrayFromMap mapper thisArg v i) = mapped δ mapper thisArg v i := by
  simp only [arrayFromMap,mapped,pure,run_if,run_done,run_call]

def validate (mapper : Value) : Effect Unit :=
  if mapper = .undefined then success ()
  else followed (slot Cell.callable mapper) fun yes =>
    if yes then success () else ReferenceRecords.failure .typeError

/-- Last Set is strict and is performed even at length zero and even for
a constructor that already established the desired length. -/
def finish (δ : Dispatch) (t : ObjectId) (n : Nat) : Effect Value :=
  followed (method δ t (.set lengthKey (.number (.ofInt n)) (.object t))) fun yes =>
    if yes then success (.object t) else ReferenceRecords.failure .typeError

theorem run_finish :
    run δ (do set t lengthKey (.number (.ofInt n)) true; return Value.object t) =
      finish δ t n := by
  simp only [set,finish,Bind.bind,pure,Program.bind_assoc,run_bind,run_invoke]
  apply congrArg (followed _)
  funext yes
  cases yes <;> simp [run_raise,run_done,followed_failure,followed_success]

/-- A single destination definition includes proxy dispatch and rejection. -/
def define (δ : Dispatch) (t : ObjectId) (k : Key) (v : Value) : Effect Unit :=
  followed (method δ t (.defineOwn k (dataDescriptor v))) fun yes =>
    if yes then success () else ReferenceRecords.failure .typeError

theorem run_define :
    run δ (createDataPropertyOrThrow t k v) = define δ t k v := by
  simp only [createDataPropertyOrThrow,createDataProperty,checkSuccess,define,Bind.bind,pure,
    run_bind,run_invoke,run_if,run_done,run_raise]

end Ecma262.Runtime.ArrayFrom
