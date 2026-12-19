module

public import Ecma262.Runtime.ArrayEnds.Items

@[expose] public section

namespace Ecma262.Runtime.ArrayEnds
open ReferenceRecords Flatten ArrayMoves
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive EndMethod where
  | pop | push | shift | unshift

def EndMethod.code : EndMethod → ArrayMethod
  | .pop => .pop
  | .push => .push
  | .shift => .shift
  | .unshift => .unshift

def EndMethod.label : EndMethod → JSString
  | .pop => lit "pop"
  | .push => lit "push"
  | .shift => lit "shift"
  | .unshift => lit "unshift"

def EndMethod.arity : EndMethod → Nat
  | .pop | .shift => 0
  | .push | .unshift => 1

theorem listed (m : EndMethod) : (m.label,m.arity,m.code) ∈ arrayMethods := by
  cases m <;> decide +kernel

def effect (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) :
    EndMethod → Effect Value
  | .pop => pop δ r recv
  | .push => push δ r recv args
  | .shift => shift δ r recv
  | .unshift => unshift δ r recv args

variable {δ : Dispatch} {h z : Heap} {o : ObjectId} {r : Realm} {recv : Value}
  {args : List Value} {i n : Nat}

theorem algorithm (op : EndMethod) :
    run δ (arrayMethod r op.code recv args) = effect δ r recv args op := by
  cases op
  · exact run_pop
  · exact run_push
  · exact run_shift
  · exact run_unshift

theorem installed (ins : Installed r h) (op : EndMethod) (recv : Value) (args : List Value)
    (initial : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy) :
    let d := ecmaDispatch initial opts host policy
    ∃ fn, Link r h op.label op.arity (.array op.code) fn ∧
      ∀ final out, Runs d h (publicCall r op.label recv args) final out ↔
        ArrayPublic.observe r fn (effect d r recv args op) h final out :=
  ArrayPublic.all_methods ins (listed op) (algorithm op)

/-- Shifting down visits 1 through n-1 in increasing order. Shifting up
visits n-1 through 0, so the source key always precedes its own overwrite. -/
theorem left_order (inside : i+1 < n) :
    (slideLeft δ o n)[i]? = some (move δ o (i+1) i) := by
  simp [slideLeft,show i < n-1 by omega,Nat.add_comm]

theorem right_order (inside : i < n) :
    (slideRight δ o n count)[i]? = some (move δ o (n-1-i) (n+count-1-i)) := by
  simp [slideRight,inside,show n-i-1 = n-1-i by omega,
    show n-1-i+count = n+count-1-i by omega]

theorem item_order (inside : args[i]? = some v) :
    (items δ o n args)[i]? = some (writeAt δ o (n+i) v) := by
  induction args generalizing i n with
  | nil => contradiction
  | cons a rest ih =>
    cases i with
    | zero => cases inside; rfl
    | succ j =>
      rw [items,List.getElem?_cons_succ,show n+j.succ = n+1+j by omega]
      exact ih inside

theorem size (δ : Dispatch) (o : ObjectId) (args : List Value) (n : Nat) :
    (items δ o n args).length = args.length := by
  induction args generalizing n <;> simp [items, *]

theorem overflow (length : ArrayPublic.receiver δ r recv h z (.ok (o,n)))
    (high : n + args.length > 2^53 - 1) :
    push δ r recv args h z (.error (.fault .typeError)) ∧
    unshift δ r recv args h z (.error (.fault .typeError)) := by
  have bound := ArrayPublic.bound length
  have positive : args.length > 0 := by omega
  constructor <;> exact .inl ⟨z,(o,n),length,by simp only [positive,high,ite_true]; exact ⟨rfl,rfl⟩⟩

end Ecma262.Runtime.ArrayEnds
