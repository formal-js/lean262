module

public import Ecma262.MathBoundary

@[expose] public section

namespace Ecma262.Runtime

/-- Methods callable without a random stream. Math.random requires a
separate state transition for each call in its realm. -/
inductive MathMethod where
  | abs | unary (op : Math.Unary) | atan2 | ceil | clz32 | floor | fround | f16round
  | hypot | imul | max | min | pow | round | sign | sqrt | sumPrecise | trunc
  deriving DecidableEq, Repr

/-- Preserve argument order even if different inputs have the same ideal
mathematical result, for example different permutations of a hypot call. -/
inductive MathInput where
  | unary (op : Math.Unary) (n : Number)
  | atan2 (y x : Number)
  | hypot (ns : List Number)
  deriving DecidableEq, Repr

def MathInput.decision : MathInput → Math.Decision
  | .unary op n => Math.decideUnary op n
  | .atan2 y x => Math.decideAtan2 y x
  | .hypot ns => Math.decideHypot ns

/-- The four inverse trigonometric functions specify inclusive result
intervals, independently of the accuracy recommended for the ideal value.
Intervals order -0 below +0, and never include NaN. The binary64 value
of π rounds down, so it is also the largest Number at most π. Scaling
by 1/2 changes only the exponent of this normal Number. -/
def MathInput.allowed (args : MathInput) (result : Number) : Prop :=
  let pi := Math.constant .pi
  match args with
  | .unary .acos _ => Math.negative result = false ∧ pi.lessThan result = some false
  | .unary .asin _ | .unary .atan _ =>
    (pi.divide (Number.ofInt 2)).lessThan (Math.absValue result) = some false
  | .atan2 _ _ => pi.lessThan (Math.absValue result) = some false
  | _ => True

/-- Each call to the implementation carries the exact request and evidence
that the corresponding algorithm delegates this input to the implementation.
Math.pow uses the same power operation as ECMAScript exponentiation. -/
structure MathPolicy where
  approximate : (args : MathInput) → (req : Math.Request) →
    args.decision = .external req → Number
  interval : ∀ (args : MathInput) req h, args.allowed (approximate args req h)

def MathPolicy.resolve (policy : MathPolicy) (args : MathInput) : Number :=
  match h : args.decision with
  | .exact n => n
  | .external req => policy.approximate args req h

theorem MathPolicy.resolve_exact (policy : MathPolicy) (args : MathInput)
    (h : args.decision = .exact n) : policy.resolve args = n := by
  unfold resolve
  split <;> grind

theorem MathPolicy.resolve_external (policy : MathPolicy) (args : MathInput)
    (h : args.decision = .external req) : policy.resolve args = policy.approximate args req h := by
  unfold resolve
  split <;> grind

theorem MathPolicy.resolve_allowed (policy : MathPolicy) (args : MathInput)
    (h : args.decision = .external req) : args.allowed (policy.resolve args) := by
  rw [policy.resolve_external args h]
  exact policy.interval args req h

theorem MathInput.zero_allowed (a : MathInput) : a.allowed Number.zero := by
  cases a with
  | unary op => cases op <;> change _ <;> unfold MathInput.allowed <;> dsimp <;> decide +kernel
  | _ => unfold MathInput.allowed <;> dsimp <;> decide +kernel

end Ecma262.Runtime
