module

public import Ecma262.Runtime.TypedFolds.History
public import Ecma262.Runtime.TypedIndex.Validation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedFolds
open ReferenceRecords
open ArrayFolds (Operation indices check checked_ok checked_error via via_any search searchWith
  formattedKey select)
open TypedIndex (validate run_validate)
open TypedPublic (publicCall Link)
open TypedConstructors (Abstract)
open CallAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def code : Operation → TypedMethod
  | .find false false => .find
  | .find false true => .findIndex
  | .find true false => .findLast
  | .find true true => .findLastIndex
  | .reduce false => .reduce
  | .reduce true => .reduceRight

theorem listed (op : Operation) : (op.label,1,code op) ∈ typedMethods := by
  cases op with
  | find d ix => cases d <;> cases ix <;> decide +kernel
  | reduce d => cases d <;> decide +kernel

/-- For every representable length the normal search uses the decimal
spelling itself. On arbitrary heaps without size invariants, keep the
full Number conversion and formatting relation. -/
def searchAt (δ : Dispatch) (r : Realm) (o : ObjectId) (n : Nat) (d : Bool)
    (pred thisArg : Value) : Effect ArrayFn.FindRecord :=
  if n < 2^53 then search δ r o pred thisArg (indices d n)
  else searchWith formattedKey δ r o pred thisArg (indices d n)

def body (δ : Dispatch) (r : Realm) (w : TypedWitness) (args : List Value) :
    Operation → Effect Value
  | .find d ix => followed (searchAt δ r w.obj w.length d (argument args 0) (argument args 1))
      (fun record => success (select ix record))
  | .reduce d => reduction δ w.obj (argument args 0) (indices d w.length) args[1]?

def effect (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value) :=
  followed (validate δ recv) fun w =>
    followed (check (argument args 0)) fun _ => body δ r w args op

variable {r caller : Realm} {δ : Dispatch} {op : Operation}
  {recv : Value} {args : List Value} {h m f : Heap} {o : ObjectId} {i n : Nat}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem get_element :
    element δ o i = TypedIndex.getElement δ o (Number.ofInt i) := TypedIndex.run_get

theorem find_via (d : Bool) (pred recv : Value) :
    run δ (ArrayFn.findViaPredicate r o n d pred recv) =
      followed (check pred) (fun _ => searchAt δ r o n d pred recv) := by
  unfold searchAt
  split
  · exact via (by assumption)
  · exact via_any

private theorem find_code (d ix : Bool) :
    run δ (TypedFn.find r d ix recv (argument args 0) (argument args 1)) =
      effect δ r (.find d ix) recv args := by
  simp only [TypedFn.find,Bind.bind,run_bind,run_validate,find_via,followed_assoc,effect,body]
  cases ix <;> simp only [Bool.false_eq_true,ite_true,ite_false,select,pure,run_done]

theorem algorithm :
    run δ (typedMethod r (code op) recv args) = effect δ r op recv args := by
  cases op with
  | find d ix => cases d <;> cases ix <;> exact find_code _ _
  | reduce d =>
    have proof (x : Bool) : run δ (TypedFn.reduce x recv (argument args 0) args[1]?) =
        effect δ r (.reduce x) recv args := by rw [run_reduce,run_validate]; rfl
    cases d <;> exact proof _

theorem installed (ins : Abstract r h) (op : Operation) (recv : Value) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    ∃ fn, Link r h op.label 1 (.typedMethod (code op)) fn ∧
      ∀ last result, Runs δ h (publicCall r op.label recv args) last result ↔
        ArrayPublic.observe r fn (effect δ r op recv args) h last result :=
  TypedPublic.all_methods ins (listed op) algorithm

theorem success_iff :
    effect δ r op recv args h f (.ok v) ↔
    ∃ w mid cb c, validate δ recv h mid (.ok w) ∧
      argument args 0 = .object cb ∧ mid.objects cb = some c ∧ c.callable = true ∧
      body δ r w args op mid f (.ok v) := by
  rw [effect,followed_ok]
  constructor
  · rintro ⟨mid,w,valid,more⟩
    obtain ⟨_,⟨⟩,ok,continued⟩ := followed_ok.mp more
    obtain ⟨rfl,cb,c,eq,found,can⟩ := checked_ok.mp ok
    exact ⟨_,_,_,_,valid,eq,found,can,continued⟩
  · rintro ⟨_,_,_,_,valid,eq,found,can,ran⟩
    exact ⟨_,_,valid,followed_ok.mpr ⟨_,(),checked_ok.mpr ⟨rfl,_,_,eq,found,can⟩,ran⟩⟩

theorem abrupt_iff :
    effect δ r op recv args h f (.error err) ↔
      validate δ recv h f (.error err) ∨
      ∃ w mid, validate δ recv h mid (.ok w) ∧
        ((f = mid ∧ err = .fault .typeError ∧
          ∀ cb, argument args 0 = .object cb → ∃ c, mid.objects cb = some c ∧ c.callable = false) ∨
         (∃ cb c, argument args 0 = .object cb ∧ mid.objects cb = some c ∧ c.callable = true ∧
            body δ r w args op mid f (.error err))) := by
  rw [effect,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨mid,w,valid,more⟩
    refine ⟨_,_,valid,?_⟩
    rcases followed_error.mp more with bad|⟨_,⟨⟩,ok,ran⟩
    · exact .inl (checked_error.mp bad)
    obtain ⟨rfl,cb,c,eq,found,can⟩ := checked_ok.mp ok
    exact .inr ⟨_,_,eq,found,can,ran⟩
  · rintro ⟨w,mid,valid,test⟩
    refine ⟨_,_,valid,followed_error.mpr ?_⟩
    rcases test with bad|⟨_,_,eq,found,can,ran⟩
    · exact .inl (checked_error.mpr bad)
    · exact .inr ⟨_,(),checked_ok.mpr ⟨rfl,_,_,eq,found,can⟩,ran⟩

end Ecma262.Runtime.TypedFolds
