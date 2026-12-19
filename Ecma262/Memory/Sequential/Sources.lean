module

public import Ecma262.Memory.Sequential.Unique

@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} {x : Execution (Fin n)} {a w : Fin n} {ws : List (Fin n)}
  {bs : Bytes} {i : Nat} {b : Fin 256}

/-- Search using the draft's address test. The block-sensitive runner
proposal is a separate operation. No sets of possible byte values are
enumerated, since a candidate already fixes all chosen values. -/
def select (x : Execution (Fin n)) (a : Fin n) (i : Nat) (b : Fin 256) :=
  (List.finRange n).find? (fun w => decide (Byte x a i w b))

theorem selected (entry : Byte x a i w b) : select x a i b = some w := by
  unfold select
  generalize found : List.find? _ _ = hit
  cases hit with
  | none =>
    exact False.elim (List.find?_eq_none.mp found w (List.mem_finRange w) (decide_eq_true entry))
  | some v =>
    have decided : decide (Byte x a i v b) = true := List.find?_some (p := fun j => decide (Byte x a i j b)) found
    have picked : Byte x a i v b := of_decide_eq_true decided
    exact congrArg some (Byte.unique rfl picked entry)

def gather (x : Execution (Fin n)) (a : Fin n) : Nat → Bytes → Option (List (Fin n))
  | _, [] => some []
  | i, b::bs => do
    let w ← select x a i b
    return w :: (← gather x a (i+1) bs)

theorem gathered (ok : BytesOk x a i ws bs) : gather x a i bs = some ws := by
  induction ws generalizing i bs with
  | nil => cases bs <;> first | rfl | contradiction
  | cons v vs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [BytesOk] at ok
      rw [gather,selected ok.1,ih ok.2]
      rfl

/-- No source is fabricated on failure. The size and byte checks
exclude an empty list for a read with a nonempty payload. -/
def inferSources (x : Execution (Fin n)) (a : Fin n) :=
  (gather x a (start (x.event a)).start (x.chosen a)).getD []

def assign (x : Execution (Fin n)) (f : Fin n → List (Fin n)) : Execution (Fin n) :=
  {x with sources := f}

theorem Local.assign (one : Local x) (f : Fin n → List (Fin n)) :
    Local (Sequential.assign x f) :=
  ⟨one.agent,one.index,one.agentSync,one.hostSync⟩

theorem bytes_assign (f : Fin n → List (Fin n)) :
    BytesOk (assign x f) a i ws bs ↔ BytesOk x a i ws bs := by
  induction ws generalizing i bs with
  | nil => cases bs <;> rfl
  | cons v vs ih =>
    cases bs with
    | nil => rfl
    | cons b bs => rw [BytesOk,BytesOk,ih]; rfl

theorem recover (one : Local x) {f : Fin n → List (Fin n)}
    (valid : (assign x f).Valid) (read : (x.event a).reads) :
    inferSources x a = f a := by
  have bytes := (((one.assign f).checked valid).2 a read).2.1
  have ok := (bytes_assign f).mp bytes
  unfold inferSources
  change BytesOk x a (start (x.event a)).start (f a) (x.chosen a) at ok
  rw [gathered ok]
  rfl

/-- This decides existence, quantifying over *all* reads-bytes-from
functions, for a supplied single-agent log with chosen values. -/
theorem exists_iff (one : Local x) :
    (∃ f, (assign x f).Valid) ↔ Check (assign x (inferSources x)) := by
  constructor
  · rintro ⟨f,valid⟩
    have ok := (one.assign f).checked valid
    refine ⟨ok.1,?_⟩
    intro a read
    obtain ⟨len,bytes,tear⟩ := ok.2 a read
    unfold Read
    simp only [assign,recover one valid (a := a) read]
    refine ⟨len,?_,tear⟩
    exact (bytes_assign _).mpr ((bytes_assign f).mp bytes)
  · exact fun ok => ⟨_,ok.valid (one.assign _)⟩


def findSources (x : Execution (Fin n)) (one : Local x) :
    Option {f : Fin n → List (Fin n) // (assign x f).Valid} :=
  if legal : Check (assign x (inferSources x)) then
    some ⟨_,legal.valid (one.assign _)⟩
  else none

theorem found_iff (one : Local x) :
    (findSources x one).isSome = true ↔ ∃ f, (assign x f).Valid := by
  rw [exists_iff one]
  unfold findSources
  split <;> simp_all

end Ecma262.Memory.Sequential
