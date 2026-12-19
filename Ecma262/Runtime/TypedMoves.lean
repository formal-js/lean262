module

public import Ecma262.Runtime.TypedMoves.Construct
public import Ecma262.Runtime.TypedMoves.Shared

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

inductive Op where
  | copyWithin | reverse | fill | toReversed
  deriving DecidableEq

def Op.code : Op → TypedMethod
  | .copyWithin => .copyWithin
  | .reverse => .reverse
  | .fill => .fill
  | .toReversed => .toReversed

def Op.label : Op → JSString
  | .copyWithin => lit "copyWithin"
  | .reverse => lit "reverse"
  | .fill => lit "fill"
  | .toReversed => lit "toReversed"

def Op.arity : Op → Nat
  | .copyWithin => 2
  | .fill => 1
  | .reverse | .toReversed => 0

theorem Op.listed (op : Op) : (op.label,op.arity,op.code) ∈ typedMethods := by
  cases op <;> decide +kernel

def effect (δ : Dispatch) (r : Realm) (op : Op) (recv : Value) (args : List Value) : Effect Value :=
  match op with
  | .copyWithin => copyWithin δ r recv (argument args 0) (argument args 1) (argument args 2)
  | .fill => fill δ r recv (argument args 0) (argument args 1) (argument args 2)
  | .reverse => reverse δ r recv
  | .toReversed => toReversed δ r recv

variable {δ : Dispatch} {r initial : Realm} {op : Op} {recv : Value}
  {args : List Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h : Heap} {fn : ObjectId}

theorem algorithm :
    run δ (typedMethod r op.code recv args) = effect δ r op recv args := by
  cases op with
  | copyWithin => exact copyWithin_eq
  | fill => exact fill_eq
  | reverse => exact reverse_eq
  | toReversed => exact toReversed_eq

/-- Installed prototype lookup and invocation, including receiver
validation, the two possible bounds snapshots, and publication of any
fault in the method's realm. All heap changes and candidate memory events
are threaded through both normal and abrupt outcomes. -/
theorem installed (ins : TypedConstructors.Abstract r h) (op : Op)
    (recv : Value) (args : List Value) :
    ∃ fn, TypedPublic.Link r h op.label op.arity (.typedMethod op.code) fn ∧
      ∀ final out, Runs (ecmaDispatch initial opts host policy) h
        (TypedPublic.publicCall r op.label recv args) final out ↔
        ArrayPublic.observe r fn (effect (ecmaDispatch initial opts host policy) r op recv args)
          h final out :=
  TypedPublic.all_methods ins op.listed (algorithm (op := op))

end Ecma262.Runtime.TypedMoves
