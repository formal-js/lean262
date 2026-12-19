module

public import Ecma262.Runtime.NumberAudit.Arguments
public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.ArraySearch
open ReferenceRecords
open OperatorsAudit (coercion run_coercion followed_assoc)
open NumberAudit (count)
open Flatten (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {z : Extended}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The exact effect of ToString(𝔽(i)). The relation is defined even
outside the range reachable by these methods. Inside the range it is a
single decimal key, with no observable BigInt or user conversion. -/
def keyAt (i : Nat) : Effect Key := fun h f out =>
  f = h ∧ ∃ s, out = .ok (.str s) ∧ (Number.ofInt i).ToString decimal s

theorem run_key (i : Nat) : run δ (indexKey i) = keyAt i := by
  simp only [indexKey,Bind.bind,pure,run_bind,OperatorsAudit.number_string,run_done]
  funext h f out
  apply propext
  simp only [keyAt,followed,OperatorsAudit.witness,success,reduceCtorEq,Except.ok.injEq]
  constructor
  · rintro (⟨_,s,⟨rfl,_,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,eq⟩,_⟩)
    · exact ⟨rfl,s.val,rfl,s.property⟩
    · contradiction
  · rintro ⟨rfl,s,rfl,repr⟩
    exact .inl ⟨_,⟨s,repr⟩,⟨rfl,_,rfl⟩,rfl,rfl⟩

theorem safe_key (choice : NumericText.Choice) (safe : i < 2^53) :
    keyAt i h final out ↔ final = h ∧ ∃ k, out = .ok k ∧ Index.Spelling k i := by
  constructor
  · rintro ⟨rfl,s,rfl,rep⟩
    exact ⟨rfl,_,rfl,s,rfl,Index.ofInt_digits i safe rep⟩
  · rintro ⟨rfl,k,rfl,spell⟩
    obtain ⟨s,rep⟩ := Number.ToString.total (Number.ofInt i) decimal
    have eq := Index.integer_unique_key ((Index.integer_iff choice k i).mpr ⟨spell,safe⟩)
      ((Index.integer_iff choice (.str s) i).mpr ⟨⟨s,rfl,Index.ofInt_digits i safe rep⟩,safe⟩)
    exact ⟨rfl,s,congrArg _ eq,rep⟩

theorem unique_key (safe : i < 2^53) :
    ∃ k, Index.Spelling k i ∧ ∀ h f out, keyAt i h f out ↔ f = h ∧ out = .ok k := by
  obtain ⟨s,rep⟩ := Number.ToString.total (Number.ofInt i) decimal
  have text := Index.ofInt_digits i safe rep
  refine ⟨.str s,⟨s,rfl,text⟩,?_⟩
  intro h f out
  constructor
  · rintro ⟨rfl,t,rfl,repr⟩
    have eq : t = s := Subtype.ext ((Index.ofInt_digits i safe repr).trans text.symm)
    subst t
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,s,rfl,rep⟩

/-- Translation of the signed finite integer into an absolute position
happens before checking the bounds. Negative fractions that truncate to
zero therefore select the first and not the last position. -/
def absolute (len : Nat) : Extended → Extended
  | .finite n => .finite (if n < 0 then len + n else n)
  | .inf s => .inf s

def normalize (δ : Dispatch) (r : Realm) (arg : Value) (len : Nat) :=
  followed (coercion δ (toNumber r.options arg)) fun n => success (absolute len (count n))

theorem run_absolute (arg : Value) (len : Nat) :
    run δ (interpret (toAbsoluteIndex r.options arg len)) = normalize δ r arg len := by
  simp only [toAbsoluteIndex,Bind.bind,interpret_bind,run_bind,
    NumberAudit.coerced_count,normalize,followed_assoc,followed_success]
  congr 1
  funext n
  cases n <;> exact run_done _

theorem normalized_object (o : ObjectId) (len : Nat) :
    normalize δ r (.object o) len =
    followed (NumberAudit.object δ r o) (fun n => success (absolute len (count n))) := by
  rw [normalize,NumberAudit.object_conversion]

theorem run_clamped (arg : Value) (len : Nat) :
    run δ (ArrayFn.clamped r arg len) =
      followed (normalize δ r arg len) fun z => success (z.clamp len) := by
  unfold ArrayFn.clamped toClampedIndex
  simp only [Bind.bind,interpret_bind,run_bind,run_absolute]
  congr 1
  funext z
  exact run_done _

theorem select_iff :
    ArrayFn.inRange len z = some i ↔ z = .finite i ∧ i < len := by
  cases z with
  | inf => simp [ArrayFn.inRange]
  | finite a =>
    simp only [ArrayFn.inRange,Extended.finite.injEq]
    split
    · simp only [Option.some.injEq]; omega
    · simp; omega

theorem forward_bound (len : Nat) (z : Extended) : z.clamp len ≤ len := by
  cases z with
  | inf s => cases s <;> simp [Extended.clamp]
  | finite a => exact Nat.min_le_left ..

theorem backward_bound (len : Nat) (z : Extended) : ArrayFn.reverseCount len z ≤ len := by
  cases z with
  | inf s => cases s <;> simp [ArrayFn.reverseCount]
  | finite a => exact Nat.min_le_left ..

/-- Algebraic forms of the while-loop guards, including both infinities. -/
theorem forward_visit :
    z.clamp len ≤ i ∧ i < len ↔ i < len ∧
      match z with
      | .inf neg => neg = true
      | .finite a => a ≤ i := by
  cases z with
  | inf s => cases s <;> simp [Extended.clamp] <;> omega
  | finite a => simp [Extended.clamp]; omega

theorem backward_visit :
    i < ArrayFn.reverseCount len z ↔ i < len ∧
      match z with
      | .inf neg => neg = false
      | .finite a => (i : Int) ≤ a := by
  cases z with
  | inf s => cases s <;> simp [ArrayFn.reverseCount]
  | finite a => simp [ArrayFn.reverseCount]; omega

end Ecma262.Runtime.ArraySearch
