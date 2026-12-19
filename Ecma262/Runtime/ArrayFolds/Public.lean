module

public import Ecma262.Runtime.ArrayFolds.Find
public import Ecma262.Runtime.ArrayFolds.Reduce

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ReferenceRecords Flatten
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

inductive Operation
  | find (descending wantIndex : Bool)
  | reduce (descending : Bool)

def Operation.code : Operation → ArrayMethod
  | .find false false => .find
  | .find false true => .findIndex
  | .find true false => .findLast
  | .find true true => .findLastIndex
  | .reduce false => .reduce
  | .reduce true => .reduceRight

def Operation.label : Operation → JSString
  | .find false false => lit "find"
  | .find false true => lit "findIndex"
  | .find true false => lit "findLast"
  | .find true true => lit "findLastIndex"
  | .reduce false => lit "reduce"
  | .reduce true => lit "reduceRight"

theorem listed (op : Operation) : (op.label,1,op.code) ∈ arrayMethods := by
  cases op with
  | find d ix => cases d <;> cases ix <;> decide +kernel
  | reduce d => cases d <;> decide +kernel

def select (wantIndex : Bool) (record : ArrayFn.FindRecord) :=
  if wantIndex then Value.number record.index else record.value

def body (δ : Dispatch) (r : Realm) (args : List Value) (o : ObjectId) (n : Nat) :
    Operation → Effect Value
  | .find d index =>
    followed (search δ r o (argument args 0) (argument args 1) (indices d n))
      (fun result => success (select index result))
  | .reduce d => reduce δ o (argument args 0) (indices d n) args[1]?

def effect (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value) :
    Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
  followed (check (argument args 0)) fun _ =>
    body δ r args o n op

variable {δ : Dispatch} {r initial : Realm} {op : Operation} {h f : Heap}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {fn : ObjectId}

private theorem after_snapshot {k l : ObjectId × Nat → Effect Value}
    (agree : ∀ o n, n < 2^53 → k (o,n) = l (o,n)) :
    followed (ArrayPublic.receiver δ r recv) k = followed (ArrayPublic.receiver δ r recv) l := by
  funext h f out
  apply propext
  apply or_congr_left
  constructor
  · rintro ⟨mid,⟨o,n⟩,ok,run⟩
    exact ⟨_,_,ok,agree o n (ArrayPublic.bound ok) ▸ run⟩
  · rintro ⟨mid,⟨o,n⟩,ok,run⟩
    exact ⟨_,_,ok,(agree o n (ArrayPublic.bound ok)).symm ▸ run⟩

private theorem search_body (d ix : Bool) :
    run δ (ArrayFn.find r d ix recv (argument args 0) (argument args 1)) =
      effect δ r (.find d ix) recv args := by
  unfold ArrayFn.find effect
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,ArrayPublic.run_receiver]
  apply after_snapshot
  intro o n safe
  simp only [Bind.bind,run_bind,via safe,followed_assoc,body]
  cases ix <;> simp only [Bool.false_eq_true,ite_true,ite_false,select,pure,run_done]

private theorem reduce_body (d : Bool) :
    run δ (ArrayFn.reduce r d recv (argument args 0) args[1]?) =
      effect δ r (.reduce d) recv args := by
  unfold ArrayFn.reduce effect
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,ArrayPublic.run_receiver]
  apply after_snapshot
  intro o n safe
  simp only [Bind.bind,run_bind,checked,present r safe,body]

theorem algorithm :
    run δ (arrayMethod r op.code recv args) = effect δ r op recv args := by
  cases op with
  | find d ix => cases d <;> cases ix <;> exact search_body _ _
  | reduce d => cases d <;> exact reduce_body _

/-- Get and call the installed method, carrying the heap after every
conversion, proxy trap and callback through either type of completion. -/
theorem installed (ins : Installed r h) (op : Operation) (recv : Value) (args : List Value) :
    let δ := ecmaDispatch initial opts host policy
    ∃ fn, Link r h op.label 1 (.array op.code) fn ∧
      ∀ f out, Runs δ h (publicCall r op.label recv args) f out ↔
        ArrayPublic.observe r fn (effect δ r op recv args) h f out :=
  ArrayPublic.all_methods ins (listed op) algorithm

theorem success_iff :
    effect δ r op recv args h f (.ok v) ↔
      ∃ o n mid cb c,
        ArrayPublic.receiver δ r recv h mid (.ok (o,n)) ∧ n < 2^53 ∧
        argument args 0 = .object cb ∧ mid.objects cb = some c ∧ c.callable = true ∧
        body δ r args o n op mid f (.ok v) := by
  rw [effect,followed_ok]
  constructor
  · rintro ⟨mid,⟨o,n⟩,got,test⟩
    obtain ⟨_,⟨⟩,check,ran⟩ := followed_ok.mp test
    obtain ⟨rfl,cb,c,eq,live,callable⟩ := checked_ok.mp check
    exact ⟨_,_,_,_,_,got,ArrayPublic.bound got,eq,live,callable,ran⟩
  · rintro ⟨o,n,mid,cb,c,got,_,eq,live,callable,ran⟩
    exact ⟨mid,(o,n),got,followed_ok.mpr ⟨_,(),checked_ok.mpr
      ⟨rfl,cb,c,eq,live,callable⟩,ran⟩⟩

/-- A length getter or coercion may throw even for a non-callable
argument. Validation uses the post-length object store and occurs once
before traversal, including for an empty list. -/
theorem abrupt_iff :
    effect δ r op recv args h f (.error err) ↔
      ArrayPublic.receiver δ r recv h f (.error err) ∨
      ∃ o n mid, ArrayPublic.receiver δ r recv h mid (.ok (o,n)) ∧ n < 2^53 ∧
        ((f = mid ∧ err = .fault .typeError ∧
          ∀ cb, argument args 0 = .object cb → ∃ c, mid.objects cb = some c ∧ c.callable = false) ∨
         (∃ cb c, argument args 0 = .object cb ∧ mid.objects cb = some c ∧ c.callable = true ∧
            body δ r args o n op mid f (.error err))) := by
  rw [effect,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨mid,⟨o,n⟩,got,test⟩
    refine ⟨_,_,_,got,ArrayPublic.bound got,?_⟩
    rcases followed_error.mp test with rejected|⟨_,⟨⟩,check,ran⟩
    · exact .inl (checked_error.mp rejected)
    · obtain ⟨rfl,cb,c,eq,live,callable⟩ := checked_ok.mp check
      exact .inr ⟨cb,c,eq,live,callable,ran⟩
  · rintro ⟨o,n,mid,got,_,test⟩
    refine ⟨mid,(o,n),got,followed_error.mpr ?_⟩
    rcases test with rejected|⟨cb,c,eq,live,callable,ran⟩
    · exact .inl (checked_error.mpr rejected)
    · exact .inr ⟨_,(),checked_ok.mpr ⟨rfl,cb,c,eq,live,callable⟩,ran⟩

end Ecma262.Runtime.ArrayFolds
