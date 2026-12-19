module

public import Ecma262.Runtime.IteratorWindowAudit.Count

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h z : Heap} {v : Value}
  {q : Count} {num : Number} {n : Nat}

def decideSize : Value → Result Nat
  | .number (.finite sign m) =>
    let k := (Number.finite sign m).intForBits
    if Number.ticks m % Number.scale ≠ 0 then .error .typeError
    else if k < 1 ∨ k > 2^32-1 then .error .rangeError
    else .ok k.toNat
  | _ => .error .typeError

def undersized (v : Value) : Result Bool :=
  if v = .undefined ∨ v = .string (lit "only-full") then .ok false
  else if v = .string (lit "allow-partial") then .ok true
  else .error .typeError

def pureResult : Result α → Effect α
  | .ok v => success v
  | .error e => ReferenceRecords.failure e

theorem run_size : run δ (LazyFn.size v) = pureResult (decideSize v) := by
  cases v <;> try exact run_raise _
  rename_i x
  cases x <;> try exact run_raise _
  rename_i sign m
  simp only [LazyFn.size,decideSize,Number.isIntegral,beq_iff_eq,pure]
  by_cases exact : Number.ticks m % Number.scale ≠ 0
  · rw [ite_eq_right exact,ite_eq_left exact]
    exact run_raise _
  rw [ite_eq_left (Classical.not_not.mp exact),ite_eq_right exact]
  split
  · exact run_raise _
  exact run_done _

theorem valid_size (ok : decideSize v = .ok n) :
    1 ≤ n ∧ n < 2^32 ∧ ∃ x, v = .number x ∧ Index.At x n := by
  cases v <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rename_i sign m
  simp only [decideSize] at ok
  split at ok
  · contradiction
  rename_i integral
  split at ok
  · contradiction
  rename_i bounds
  cases ok
  have eq := Nat.mod_add_div (Number.ticks m) Number.scale
  rw [Classical.not_not.mp integral,Nat.zero_add,Nat.mul_comm] at eq
  simp only [Number.intForBits] at bounds ⊢
  cases sign
  · simp only [Number.signed,Bool.false_eq_true,ite_false,Int.toNat_natCast] at *
    exact ⟨by omega,by omega,_,rfl,m,rfl,eq.symm⟩
  · simp only [Number.signed,ite_true] at bounds
    have neg (x : Nat) : -(x : Int) < 1 := by omega
    exact False.elim (bounds (.inl (neg _)))

theorem run_partial : run δ (LazyFn.allowPartial v) = pureResult (undersized v) := by
  unfold LazyFn.allowPartial undersized
  split
  · exact run_done _
  split
  · exact run_done _
  exact run_raise _

/-- Check the untruncated upper bound in units of 2⁻¹⁰⁷⁴, then
truncate towards zero before checking the lower bound. -/
def count : Number → Option Count
  | .nan | .inf true => none
  | .inf false => some .forever
  | .finite sign m =>
    let ticks := Number.signed sign (Number.ticks m)
    let whole := Number.signed sign (Number.ticks m / Number.scale)
    if (↑((2^53-1 : Nat)*Number.scale) : Int) < ticks then none
    else if whole < 0 then none
    else some (.finite whole.toNat)

theorem valid_count (ok : count num = some q) : q.safe := by
  cases num with
  | nan => contradiction
  | inf neg => cases neg <;> cases ok; trivial
  | finite sign m =>
    simp only [count] at ok
    split at ok
    · contradiction
    rename_i bound
    split at ok
    · contradiction
    cases ok
    cases sign
    · simp only [Number.signed,Bool.false_eq_true,ite_false,Int.ofNat_lt] at bound
      simp only [Number.signed,Bool.false_eq_true,ite_false,Int.toNat_natCast,Count.safe]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < Number.scale)).mpr
        (Nat.lt_of_le_of_lt (Nat.le_of_not_gt bound)
          (Nat.mul_lt_mul_of_pos_right (by decide) (by decide)))
    · have below (x : Nat) : (-(x : Int)).toNat < 2^53 := by omega
      exact below _

private theorem max_as_number :
    Number.ofInt (2^53 - 1) = Number.ofInt ((2^53-1 : Nat) : Int) := by
  rw [show (2^53 - 1 : Int) = ((2^53-1 : Nat) : Int) by decide]

theorem exceeds (sign : Bool) (m : Magnitude) :
    ((Number.ofInt (2^53 - 1)).lessThan (.finite sign m) == some true) = true ↔
      (↑((2^53-1 : Nat)*Number.scale) : Int) < Number.signed sign (Number.ticks m) := by
  obtain ⟨_,eq,ticks⟩ := Index.at_ofInt (2^53-1) (by decide)
  rw [max_as_number,eq,Number.lessThan,ticks,beq_iff_eq,Option.some.injEq,decide_eq_true_eq]
  rfl

def allowed (num : Number) : Effect Number :=
  match count num with
  | none => ReferenceRecords.failure .rangeError
  | some q => success q.number

def limit (δ : Dispatch) (r : Realm) (arg : Value) : Effect Number :=
  followed (coercion δ (toNumber r.options arg)) allowed

theorem run_limit : run δ (LazyFn.limit r v) = limit δ r v := by
  unfold LazyFn.limit limit
  simp only [Bind.bind,pure]
  rw [run_bind,run_coercion]
  congr 1; funext num
  cases num with
  | nan => exact run_raise _
  | inf neg => cases neg; exact run_done _; exact run_raise _
  | finite sign m =>
    simp only [Number.isNaN,Number.isFinite,Bool.true_and,Bool.false_eq_true,ite_false,
      exceeds,allowed,count]
    split
    · exact run_raise _
    change run δ (if (Number.finite sign m).intForBits < 0 then .raise .rangeError
      else .done (Number.ofInt (Number.finite sign m).intForBits)) = _
    generalize e : Number.signed sign (Number.ticks m / Number.scale) = w
    have eq : (Number.finite sign m).intForBits = w := e
    rw [eq]
    split
    · exact run_raise _
    rename_i lo
    simp only [Count.number]
    rw [Int.toNat_of_nonneg (Int.not_lt.mp lo)]
    exact run_done _

theorem limit_ok {x : Number} :
    limit δ r v h z (.ok x) ↔ ∃ original q, coercion δ (toNumber r.options v) h z (.ok original) ∧
      count original = some q ∧ q.safe ∧ x = q.number := by
  constructor
  · intro ok
    obtain ⟨_,value,coerce,checked⟩ := followed_ok.mp ok
    unfold allowed at checked
    cases e : count value <;> rw [e] at checked
    · cases checked.2
    rename_i q
    obtain ⟨rfl,eq⟩ := checked
    exact ⟨value,q,coerce,e,valid_count e,Except.ok.inj eq⟩
  · rintro ⟨value,q,coerce,e,_,rfl⟩
    exact .inl ⟨z,value,coerce,by rw [allowed,e]; exact ⟨rfl,rfl⟩⟩

end Ecma262.Runtime.IteratorWindowAudit
