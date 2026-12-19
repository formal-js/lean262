module

public import Ecma262.Runtime.Atomics
public import Ecma262.Runtime.MemoryTrace
public import Ecma262.Memory.Composition

@[expose] public section

namespace Ecma262.Runtime.AtomicModification
open Buffer Memory

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The closures of Atomics.add/sub, the three bitwise operations, and
the second projection used by exchange and a successful compareExchange. -/
inductive Kind where
  | arithmetic (subtract : Bool)
  | bitwise (op : BitOp)
  | second

def Kind.method : Kind → AtomicMethod
  | .arithmetic false => .add
  | .arithmetic true => .sub
  | .bitwise .and => .and
  | .bitwise .or => .or
  | .bitwise .xor => .xor
  | .second => .exchange

def Kind.modifier : Kind → Element → AgentSettings → ModifyBytes
  | .arithmetic sub => atomicArithmetic sub
  | .bitwise op => fun _ _ => atomicBits op
  | .second => fun _ _ _ bytes => bytes

theorem dispatch (r : Realm) (kind : Kind) (args : List Value) :
    atomicMethod r kind.method args = atomicReadModifyWrite r
      (argument args 0) (argument args 1) (argument args 2) kind.modifier := by
  rcases kind with ⟨_|_⟩|⟨_|_|_⟩|_ <;> rfl

variable {t : Element} {x y : Bytes} {agent : AgentSettings} {kind : Kind}

/-- sec-arraybuffer-notation. A closed modifier has the function space
Bytes → Bytes → Bytes. For the integer element types admitted by Atomics,
no observable choice other than the captured byte order enters the
arithmetic. In particular even NaN-encoding and lock-free policies are
irrelevant. The equality holds extensionally, including malformed lists. -/
theorem captured (integer : t.noTear true = true) {other : AgentSettings}
    (same : agent.littleEndian = other.littleEndian) :
    kind.modifier t agent = kind.modifier t other := by
  cases kind with
  | second | bitwise => rfl
  | arithmetic sub =>
    funext a b
    by_cases ha : a.length = t.size
    · by_cases hb : b.length = t.size
      · simp only [Kind.modifier,atomicArithmetic,dite_eq_left ha,dite_eq_left hb,same]
        cases t <;> first | contradiction | rfl
      · simp [Kind.modifier,atomicArithmetic,hb]
    · simp [Kind.modifier,atomicArithmetic,ha]

theorem size (hx : x.length = t.size) (hy : y.length = t.size) :
    (kind.modifier t agent x y).length = t.size := by
  cases kind with
  | arithmetic sub => exact atomicArithmetic_size sub t agent x y hx hy
  | bitwise op => exact (atomicBits_size op x y (hx.trans hy.symm)).trans hx
  | second => exact hy

/-- Explicitly typed arithmetic on decoded operands. An impossible
mixed pair of Number and BigInt is eliminated by the element witness. -/
def combine (sub : Bool) (a b : Numeric) (left : t.compatible a) (right : t.compatible b) :
    {v : Numeric // t.compatible v} :=
  match a,b with
  | .number m,.number n => ⟨.number (if sub then m.subtract n else m.add n),left⟩
  | .bigint m,.bigint n => ⟨.bigint (if sub then BigInt.subtract m n else BigInt.add m n),left⟩
  | .number _,.bigint _ => False.elim (Bool.false_ne_true (Eq.trans (Eq.symm left) right))
  | .bigint _,.number _ => False.elim (Bool.false_ne_true (Eq.trans (Eq.symm right) left))

def formula (kind : Kind) (little : Bool) (hx : x.length = t.size) (hy : y.length = t.size) :
    Bytes :=
  match kind with
  | .arithmetic sub =>
    let z := combine sub (rawBytesToNumeric t x little hx) (rawBytesToNumeric t y little hy)
      (t := t) (decoded_compatible t x little hx) (decoded_compatible t y little hy)
    numericToRawBytes canonicalNaN 0 t z.val little z.property
  | .bitwise op => byteListBitwiseOp op x y (hx.trans hy.symm)
  | .second => y

theorem formula_eq (integer : t.noTear true = true) (hx : x.length = t.size) (hy : y.length = t.size) :
    kind.modifier t agent x y = formula kind agent.littleEndian hx hy := by
  rw [captured (agent := agent) (other := {littleEndian := agent.littleEndian}) integer rfl]
  cases kind with
  | second => rfl
  | bitwise op => simp [Kind.modifier,atomicBits,formula,hx.trans hy.symm]
  | arithmetic sub =>
    simp only [Kind.modifier,atomicArithmetic,dite_eq_left hx,dite_eq_left hy,formula]
    cases t <;> first | contradiction | rfl

end Ecma262.Runtime.AtomicModification
