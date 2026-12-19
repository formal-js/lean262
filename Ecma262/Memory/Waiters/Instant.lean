module

public import Ecma262.Memory.Waiters

@[expose] public section

namespace Ecma262.Memory.Waiters

namespace Instant
set_option exponentiation.threshold 2200

/-- Round up only when choosing a millisecond at which to sample the
host clock. The waiter retains its actual mathematical deadline. -/
def ceil (n d : Nat) := if n = 0 then 0 else (n + d - 1) / d

theorem ceil_le (n d ms : Nat) (pos : 0 < d) : ceil n d ≤ ms ↔ n ≤ ms * d := by
  unfold ceil
  split
  · subst n; simp
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

def first (t : Time) := ceil (t.halves + t.fraction.nonzero.toNat) (2 * Number.scale)

theorem first_le (t : Time) (ms : Nat) :
    first t ≤ ms ↔ Deadline.due (some t) (ms : Int) := by
  rw [first,ceil_le _ _ _ (by decide)]
  simp only [Deadline.due]
  have eq : 2 * (ms : Int) * Number.scale = (↑(ms * (2 * Number.scale)) : Int) := by
    simp [Int.mul_comm,Int.mul_left_comm]
  rw [eq]
  generalize ms * (2 * Number.scale) = z
  cases t.fraction.nonzero <;> simp <;> omega

def delay : Number → Nat
  | .finite false m => ceil (Number.ticks m) Number.scale
  | _ => 0

theorem delay_le (ms : Nat) (d : Number) (finite : d.isFinite = true) :
    delay d ≤ ms ↔ (Time.ofMillis ms).atLeast d := by
  cases d with
  | nan | inf => contradiction
  | finite neg m =>
    cases neg
    · rw [delay,ceil_le _ _ _ (by decide)]
      exact (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).symm
    · exact iff_of_true (Nat.zero_le _) trivial

def utc (ms : Nat) : Option Date.Time :=
  if ok : ms ≤ 8640000000000000 then some ⟨ms,by omega⟩ else none

theorem utc_iff (ms : Nat) (t : Date.Time) : utc ms = some t ↔ t.val = ms := by
  unfold utc
  split
  · simp [Subtype.ext_iff,eq_comm]
  · have := t.property; simp; omega

def alarm (base : Nat) : Deadline → Option Date.Time
  | none => none
  | some t => utc (max base (first t))

theorem alarm_iff (base : Nat) (d : Deadline) (now : Date.Time) :
    alarm base d = some now ↔ base ≤ now.val ∧ Deadline.due d now.val ∧
      ∀ u : Date.Time, base ≤ u.val → Deadline.due d u.val → now.val ≤ u.val := by
  cases d with
  | none => simp [alarm,Deadline.due]
  | some t =>
    rw [alarm,utc_iff]
    have exactDue (u : Date.Time) (ge : base ≤ u.val) :
        Deadline.due (some t) u.val ↔ first t ≤ u.val.toNat := by
      rw [first_le,Int.toNat_of_nonneg (by omega)]
    constructor
    · intro eq
      refine ⟨by omega,(exactDue now (by omega)).mpr (by omega),?_⟩
      intro u ge due
      have := (exactDue u ge).mp due
      omega
    · rintro ⟨ge,due,least⟩
      have := (exactDue now ge).mp due
      let u : Date.Time := ⟨↑(max base (first t)),by have := now.property; omega⟩
      have value : u.val = ↑(max base (first t)) := rfl
      have past : base ≤ u.val := by omega
      have hi := least u past ((exactDue u past).mpr (by omega))
      omega

/-- No UTC sample in the Date domain satisfies these two constraints. -/
theorem missed {base : Nat} {d : Deadline} (absent : alarm base d = none)
    (t : Date.Time) (later : base ≤ t.val) : ¬ Deadline.due d t.val := by
  intro due
  cases d with
  | none => contradiction
  | some value =>
    have le : first value ≤ t.val.toNat := by
      rw [first_le,Int.toNat_of_nonneg (by omega)]
      exact due
    have enough : max base (first value) ≤ 8640000000000000 := by have := t.property; omega
    simp [alarm,utc,enough] at absent

def later (a b : Date.Time) : Date.Time := if a.val ≤ b.val then b else a

theorem later_val (a b : Date.Time) : (later a b).val = max a.val b.val := by
  unfold later
  split <;> omega

/-- For a scheduled job our host waits at least the requested delay
even if wall time has already advanced while the job was queued. -/
def delivery (base : Nat) (d : Number) (deadline : Deadline) : Option Date.Time :=
  alarm (base + delay d) deadline

theorem delivery_ready {base : Nat} {d : Number} {deadline : Deadline} {now : Date.Time}
    (finite : d.isFinite = true) (eq : delivery base d deadline = some now) :
    base ≤ now.val ∧ Deadline.due deadline now.val ∧
      (Time.ofMillis (now.val.toNat - base)).atLeast d := by
  obtain ⟨past,due,_⟩ := (alarm_iff _ _ _).mp eq
  exact ⟨by omega,due,(delay_le _ _ finite).mp (by omega)⟩

end Instant
end Ecma262.Memory.Waiters
