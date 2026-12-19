module

public import Ecma262.Runtime.TypedIndex.Validation
public import Ecma262.IndexProof
public import Ecma262.Runtime.StringInstances

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {x : Number} {e : Buffer.Element} {order : Memory.Order}

open Number
variable {s : JSString}

theorem key (text : s.val = digits decimal i) (safe : i < 2^53) :
    run δ (typedArrayKey r (.str s)) = success (some (Number.ofInt i)) := by
  funext h final out; apply propext
  simp only [run,typedArrayKey,Index.canonical_runs,Index.canonical_digits _ text safe,success]
  simp

theorem typed_has (text : s.val = digits decimal i) (safe : i < 2^53) :
    run δ (typedHas r o (.str s)) = valid δ o (Number.ofInt i) := by
  simp only [typedHas,Bind.bind,run_bind,key text safe,followed_success,run_valid]

theorem has (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some view) (text : s.val = digits decimal i) (safe : i < 2^53) :
    method dispatch o (.has (.str s)) h final out ↔
      valid dispatch o (Number.ofInt i) h final out := by
  let caller := (h.contexts.head?.map ExecutionContext.realm).getD initial
  have body : (dispatch).body h.contexts o c (.has (.str s)) = some (typedHas caller o (.str s)) := by
    simp [ecmaDispatch,runtimeDispatch,plain,typed,typedArrayBody,caller]
  rw [← typed_has (r := caller) text safe,← run_invoke]
  exact StringInstances.invoke_iff found body

end Ecma262.Runtime.TypedIndex
