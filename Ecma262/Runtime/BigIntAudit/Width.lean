module

public import Ecma262.Runtime.BigIntAudit.Installation
public import Ecma262.Runtime.OperatorsAudit.Coercion
public import Ecma262.ValueDomain.PowerAudit.Fixed

@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}

open ReferenceRecords OperatorsAudit
open ValueDomain.Word (InRange fixed_identity fixed_range)

namespace Width

/-- Unique width-limited integer with the same residue. There is only
one zero-bit value, including in the signed case. -/
def Fits (signed : Bool) (w : Nat) (z k : Int) : Prop :=
  (if w = 0 then k = 0 else InRange k signed w) ∧ k % 2^w = z % 2^w

def cut (signed : Bool) (w : Nat) (z : Int) : Int :=
  if p : 0 < w then toFixedSizeInteger (.finite z) signed w p else 0

theorem cut_iff (signed : Bool) (w : Nat) (z k : Int) :
    k = cut signed w z ↔ Fits signed w z k := by
  by_cases zero : w = 0
  · subst w; simp [Fits,cut]
  have p : 0 < w := Nat.pos_of_ne_zero zero
  rw [cut,dite_eq_left p,Fits,ite_eq_right zero]
  constructor
  · rintro rfl
    exact ⟨fixed_range _ _ _ p,fixed_residue _ _ _ p⟩
  · rintro ⟨range,eq⟩
    conv => lhs; rw [← fixed_identity signed w p range]
    simp only [toFixedSizeInteger,eq]

theorem unique (signed : Bool) (w : Nat) (z : Int) : ∃ k, Fits signed w z k ∧ ∀ j, Fits signed w z j → j = k :=
  ⟨_,(cut_iff signed w z _).mp rfl,fun _ => (cut_iff signed w z _).mpr⟩

theorem unsigned (w : Nat) (z : Int) : cut false w z = z % 2^w := by
  cases w <;> simp [cut,toFixedSizeInteger]

theorem signed_cut (w : Nat) (z : Int) :
    cut true w z = if 2 * (z % 2^w) ≥ 2^w then z % 2^w - 2^w else z % 2^w := by
  cases w with
  | zero => simp [cut]
  | succ n =>
    simp only [cut,Nat.succ_pos,dite_true,toFixedSizeInteger,true_and,Nat.add_sub_cancel,
      Int.pow_succ]
    split <;> split <;> omega

def narrow (signed : Bool) (r : Realm) (bits value : Value) : Program Value := do
  let width ← interpret (toIndex r.options bits)
  let n ← interpret (toBigInt r.options value)
  return .bigint (cut signed width n)

def method (signed : Bool) : Method := if signed then .asIntN else .asUintN

theorem program (signed : Bool) (r : Realm) (fn : ObjectId) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options) :
    builtinCall r fn (method signed).code recv args opts =
      narrow signed r (argument args 0) (argument args 1) := by
  cases signed
  · change Program.bind (interpret (asUintN _ _ _)) _ = _
    simp only [narrow,asUintN,Bind.bind,interpret_bind,Program.bind_assoc,unsigned]
    rfl
  · change Program.bind (interpret (asIntN _ _ _)) _ = _
    simp only [narrow,asIntN,Bind.bind,interpret_bind,Program.bind_assoc]
    apply congrArg (Program.bind _)
    funext w
    apply congrArg (Program.bind _)
    funext z
    split <;> simp only [cut, *,dite_true,dite_false] <;> rfl

def indexCheck (e : Extended) : Effect Nat :=
  match e with
  | .finite i => if 0 ≤ i ∧ i < 2^53 then success i.toNat else failure .rangeError
  | .inf _ => failure .rangeError

noncomputable def index (δ : Dispatch) (r : Realm) (bits : Value) : Effect Nat :=
  followed (coercion δ (toNumber r.options bits)) fun n => indexCheck (ValueDomain.Word.integer n)

theorem index_steps :
    run δ (interpret (toIndex r.options bits)) = index δ r bits := by
  rw [toIndex,ValueDomain.Word.integer_steps]
  simp only [Bind.bind,interpret_bind,Program.bind_assoc,run_bind,run_coercion,index]
  apply congrArg (followed _)
  funext n
  dsimp only [pure,interpret,Program.bind,coercion]
  rw [followed_success]
  cases ValueDomain.Word.integer n with
  | inf => rfl
  | finite i => dsimp only [indexCheck]; split <;> rfl

def primitive (v : Value) : Effect Int :=
  match v with
  | .bigint n => success n
  | .boolean b => success (if b then 1 else 0)
  | .string s =>
    match NumericText.stringToBigInt s with
    | some n => success n
    | none => failure .syntaxError
  | _ => failure .typeError

def integer (δ : Dispatch) (r : Realm) (v : Value) : Effect Int :=
  followed (coercion δ (toPrimitive r.options v .number)) (fun p => primitive p.val)

theorem integer_steps :
    run δ (interpret (toBigInt r.options value)) = integer δ r value := by
  simp only [toBigInt,Bind.bind,interpret_bind,run_bind,run_coercion,integer]
  apply congrArg (followed _)
  funext x
  obtain ⟨a,p⟩ := x
  cases a <;> try rfl
  rename_i s
  dsimp only [primitive]
  cases NumericText.stringToBigInt s <;> rfl

noncomputable def effect (δ : Dispatch) (r : Realm) (signed : Bool) (bits arg : Value) : Effect Value :=
  followed (index δ r bits) fun w => followed (integer δ r arg) fun z =>
    success (.bigint (cut signed w z))

theorem narrow_steps :
    run δ (narrow signed r bits value) = effect δ r signed bits value := by
  simp only [narrow,Bind.bind,run_bind,index_steps,integer_steps,effect,
    show @Pure.pure Program _ _ = @Program.done _ from rfl,run_done]

theorem normal :
    effect δ r signed bits value h final (.ok v) ↔
      ∃ mid w z k, index δ r bits h mid (.ok w) ∧ integer δ r value mid final (.ok z) ∧
        Fits signed w z k ∧ v = .bigint k := by
  simp only [effect,followed_ok,success,← cut_iff]
  grind

theorem abrupt :
    effect δ r signed bits value h final (.error e) ↔
      index δ r bits h final (.error e) ∨
        ∃ mid w, index δ r bits h mid (.ok w) ∧ integer δ r value mid final (.error e) := by
  simp [effect,followed_error,success]

end Width
end Ecma262.Runtime.BigIntAudit
