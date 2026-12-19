module

public import Ecma262.Runtime.ArrayMoves.Positions

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Op where
  | copyWithin | reverse | fill | toReversed
  deriving DecidableEq

def Op.code : Op → ArrayMethod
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

theorem Op.listed (op : Op) : (op.label,op.arity,op.code) ∈ arrayMethods := by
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

theorem array_eq :
    run δ (arrayMethod r op.code recv args) = effect δ r op recv args := by
  cases op with
  | copyWithin => exact copyWithin_eq
  | fill => exact fill_eq
  | reverse => exact reverse_eq
  | toReversed => exact toReversed_eq

theorem algorithm :
    run δ (builtinCall r fn (.array op.code) recv args opts) = effect δ r op recv args :=
  array_eq (op := op)

/-- Read the initialized prototype method, enter its realm, and restore
the caller including publication of abrupt completions. No array-receiver,
trap-purity, non-overlap or successful-conversion assumption is needed. -/
theorem installed (ins : Flatten.Installed r h) (op : Op) (recv : Value) (args : List Value) :
    ∃ fn, Flatten.Link r h op.label op.arity (.array op.code) fn ∧
      ∀ final out, Runs (ecmaDispatch initial opts host policy) h
        (Flatten.publicCall r op.label recv args) final out ↔
        ArrayPublic.observe r fn (effect (ecmaDispatch initial opts host policy) r op recv args)
          h final out :=
  ArrayPublic.all_methods ins op.listed (array_eq (op := op))

end Ecma262.Runtime.ArrayMoves
