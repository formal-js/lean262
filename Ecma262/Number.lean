module

public import Ecma262.BigInt

@[expose] public section

namespace Ecma262
/-- Finite magnitudes are the concatenation of the 11 exponent bits and
52 fraction bits, excluding the all-ones exponent. The sign is separate. -/
abbrev Magnitude := Fin (2047 * 2^52)
inductive Number where
  | nan
  | inf (negative : Bool)
  | finite (negative : Bool) (m : Magnitude)
  deriving DecidableEq, Repr

namespace Number
set_option exponentiation.threshold 2200
def zero := finite false 0
def negZero := finite true 0
def one := finite false ⟨1023 * 2^52, by decide⟩
def scale : Nat := 2^1074
def ticks (m : Magnitude) : Nat :=
  let e := m.val / 2^52
  if e = 0 then m.val else (2^52 + m.val % 2^52) * 2^(e-1)

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- Quotient rounded to nearest, ties to even. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d ∨ (twice = d ∧ q % 2 = 1) then q + 1 else q

/-- Round n/d units of 2^(-1074). A carry out of the significand
increments the biased exponent, including overflow to infinity. -/
def roundTicks (neg : Bool) (n d : Nat) (_ : 0 < d) : Number :=
  let shift := (n / d).log2 - 52
  let rank := shift * 2^52 + roundEven n (d * 2^shift)
  if h : rank < 2047 * 2^52 then finite neg ⟨rank, h⟩ else inf neg

def ofInt (z : Int) := roundTicks (z < 0) (z.natAbs * scale) 1 (by decide)
def isZero : Number → Bool | .finite _ m => m == 0 | _ => false
def isNaN : Number → Bool | .nan => true | _ => false
def isFinite : Number → Bool | .finite .. => true | _ => false
def isIntegral : Number → Bool
  | .finite _ m => ticks m % scale == 0
  | _ => false

def unaryMinus : Number → Number
  | .nan => .nan
  | .inf s => .inf (!s)
  | .finite s m => .finite (!s) m

def add : Number → Number → Number
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, _ | _, .inf a => .inf a
  | .finite a m, .finite b n =>
    let z := signed a (ticks m) + signed b (ticks n)
    roundTicks (decide (z < 0) || (a && b)) z.natAbs 1 (by decide)

def subtract (x y : Number) := add x y.unaryMinus

def multiply : Number → Number → Number
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => .inf (a ^^ b)
  | .inf a, .finite b m | .finite b m, .inf a =>
    if m = 0 then .nan else .inf (a ^^ b)
  | .finite a m, .finite b n =>
    roundTicks (a ^^ b) (ticks m * ticks n) scale (Nat.pow_pos (by decide))

theorem ticks_positive (m : Magnitude) (h : m ≠ 0) : 0 < ticks m := by
  simp only [ticks]
  split
  · exact Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

def divide : Number → Number → Number
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | .inf a, .finite b _ => .inf (a ^^ b)
  | .finite a _, .inf b => .finite (a ^^ b) 0
  | .finite a m, .finite b n =>
    if h : n = 0 then if m = 0 then .nan else .inf (a ^^ b)
    else roundTicks (a ^^ b) (ticks m * scale) (ticks n) (ticks_positive n h)

def remainder : Number → Number → Number
  | .nan, _ | _, .nan | .inf _, _ => .nan
  | x, .inf _ => x
  | .finite a m, .finite _ n =>
    if n = 0 then .nan else roundTicks a (ticks m % ticks n) 1 (by decide)

def lessThan : Number → Number → Option Bool
  | .nan, _ | _, .nan => none
  | .inf a, .inf b => some (a && !b)
  | .inf a, _ => some a
  | _, .inf b => some (!b)
  | .finite a m, .finite b n => some (decide (signed a (ticks m) < signed b (ticks n)))

def sameValue (x y : Number) := decide (x = y)
def canonical (x : Number) := if x.isZero then zero else x
def sameValueZero (x y : Number) := sameValue x.canonical y.canonical
def equal (x y : Number) := !x.isNaN && !y.isNaN && sameValueZero x y

/-- The final branch of Number::exponentiate asks the implementation
for an implementation-approximated power. This request is kept observable. -/
inductive Power where
  | exact (result : Number)
  | approximate (base exponent : Number)
  deriving DecidableEq, Repr

def exponentiate (x y : Number) : Power := Id.run do
  if y.isNaN then return .exact .nan
  if y.isZero then return .exact one
  let positive := lessThan zero y == some true
  let odd := match y with
    | .finite _ m => isIntegral y && ticks m / scale % 2 == 1
    | _ => false
  match x with
  | .nan => return .exact .nan
  | .inf s => return .exact (if positive then .inf (s && odd) else .finite (s && odd) 0)
  | .finite s m =>
    if m = 0 then return .exact (if positive then .finite (s && odd) 0 else .inf (s && odd))
    if let .inf neg := y then
      if ticks m = scale then return .exact .nan
      return .exact (if decide (ticks m > scale) ^^ neg then .inf false else zero)
    if s && !y.isIntegral then return .exact .nan
    return .approximate x y

/-- Truncation with the special nonfinite cases of ToInt32 and ToUint32. -/
def intForBits : Number → Int
  | .finite s m => signed s (ticks m / scale)
  | _ => 0
def bits (x : Number) := BitVec.ofInt 32 x.intForBits
def toInt32 (x : Number) := x.bits.toInt
def toUint32 (x : Number) := x.bits.toNat
def bitwiseNOT (x : Number) := ofInt (~~~x.bits).toInt
def leftShift (x y : Number) := ofInt (x.bits <<< (y.toUint32 % 32)).toInt
def signedRightShift (x y : Number) := ofInt (x.toInt32 / 2^(y.toUint32 % 32))
def unsignedRightShift (x y : Number) := ofInt (x.toUint32 >>> (y.toUint32 % 32) : Nat)
def bitwiseOp (op : BitOp) (x y : Number) : Number :=
  let b := match op with
    | .and => x.bits &&& y.bits
    | .xor => x.bits ^^^ y.bits
    | .or => x.bits ||| y.bits
  ofInt b.toInt
def bitwiseAND := bitwiseOp .and
def bitwiseXOR := bitwiseOp .xor
def bitwiseOR := bitwiseOp .or

/-- Number::toString permits multiple shortest significands. -/
structure Numeral where
  n : Int
  k : Nat
  s : Nat

def Numeral.represents (w : Numeral) (b : Radix) (m : Magnitude) : Prop :=
  let e := w.n - w.k
  1 ≤ w.k ∧ b.val^(w.k - 1) ≤ w.s ∧ w.s < b.val^w.k ∧
  roundTicks false (w.s * b.val^e.toNat * scale) (b.val^(-e).toNat)
    (Nat.pow_pos (by have := b.property; omega)) = .finite false m

def Numeral.format (w : Numeral) (b : Radix) : Units :=
  let ds := digits b w.s
  let i := w.n.toNat
  if b.val ≠ 10 ∨ (-5 ≤ w.n ∧ w.n ≤ 21) then
    if w.n ≥ w.k then ds ++ List.replicate (i - w.k) 48
    else if w.n > 0 then ds.take i ++ [46] ++ ds.drop i
    else [48,46] ++ List.replicate w.n.natAbs 48 ++ ds
  else
    ds.take 1 ++ (if w.k = 1 then [] else [46] ++ ds.drop 1) ++
      [101, if w.n < 0 then 45 else 43] ++ digits decimal (w.n-1).natAbs

def ToString (x : Number) (b : Radix) (out : JSString) : Prop :=
  match x with
  | .nan => out.val = [78,97,78]
  | .inf s => out.val = (if s then [45] else []) ++ [73,110,102,105,110,105,116,121]
  | .finite s m =>
    if m = 0 then out.val = [48]
    else ∃ w : Numeral, w.represents b m ∧
      (∀ w' : Numeral, w'.represents b m → w.k ≤ w'.k) ∧
      out.val = (if s then [45] else []) ++ w.format b

theorem negate_twice (x : Number) : x.unaryMinus.unaryMinus = x := by
  cases x <;> simp [unaryMinus]

theorem canonical_idempotent (x : Number) : x.canonical.canonical = x.canonical := by
  unfold canonical; split <;> simp_all [zero, isZero]

theorem ties_even (n d : Nat) (h : 2 * (n % d) = d) : roundEven n d % 2 = 0 := by
  unfold roundEven; simp only; split <;> omega
end Number
theorem Number.scale_int_pos : 0 < (Number.scale : Int) := by
  exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))

end Ecma262
