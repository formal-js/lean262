import Ecma262
open Ecma262
def decode (bits : Int) := Buffer.Format.binary64.decode bits.toNat

def checkNumbers (a b : Int) (expected : List Int) : Bool :=
  let x := decode a
  let y := decode b
  let results := [x.add y, x.subtract y, x.multiply y, x.divide y, x.remainder y,
    x.leftShift y, x.signedRightShift y, x.unsignedRightShift y, x.bitwiseAND y,
    x.bitwiseXOR y, x.bitwiseOR y, x.bitwiseNOT, Buffer.Format.binary32.narrow x,
    Math.sqrtValue x, Math.absValue x, Math.integerValue .round x, Math.integerValue .floor x,
    Math.integerValue .ceil x, Math.integerValue .trunc x, Math.signValue x, Math.clz32Value x,
    Math.lesser x y, Math.greater x y, Number.ofInt (x.bits * y.bits).toInt]
  let results := if expected.length = 25 then results ++ [Buffer.Format.binary16.narrow x] else results
  decide (results = expected.map decode)

def checkBig (x y k : Int) (expected : List Int) : Bool :=
  match BigInt.divide x y, BigInt.remainder x y with
  | .ok q, .ok r =>
    [BigInt.bitwiseAND x y, BigInt.bitwiseXOR x y, BigInt.bitwiseOR x y, BigInt.bitwiseNOT x,
     q, r, BigInt.leftShift x k, BigInt.signedRightShift x k] == expected
  | _, _ => false

def checkDate (ms : Int) (expected : List Int) : Bool :=
  if h : -8640000000000000 ≤ ms ∧ ms ≤ 8640000000000000 then
    let t : Date.Time := ⟨ms,h⟩
    [Date.yearFromTime t, (Date.monthFromTime t).val, Date.dateFromTime t, Date.weekDay t,
      Date.hourFromTime t, Date.minuteFromTime t, Date.secondFromTime t, Date.millisecondFromTime t] == expected
  else false

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut checks := 0
  let mut rows := 0
  let mut products := 0
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    let fields := s.trimAscii.toString.splitOn " "
    let some args := fields.tail.mapM String.toInt? | throw (IO.userError "Invalid input")
    if let (some "N",a :: b :: _ :: _ :: actual :: _) := (fields.head?,args) then
      unless (decode a).multiplySteps (decode b) == decode actual do
        throw (IO.userError s!"Number::multiply numbered steps differ from the engine on row {rows+1}")
      products := products + 1
    let (passed, count) := match fields.head?, args with
      | some "N", a :: b :: ns => (checkNumbers a b ns, ns.length)
      | some "B", a :: b :: k :: ns => (checkBig a b k ns, ns.length)
      | some "D", t :: ns => (checkDate t ns, ns.length)
      | _, _ => (false, 0)
    unless passed do throw (IO.userError s!"Mismatch on row {rows+1} {s}")
    rows := rows + 1
    checks := checks + count
  unless rows = 1343 do throw (IO.userError s!"Unexpected vector count {rows}")
  IO.println s!"{checks} IEEE arithmetic, conversion and date results agree on {rows} input vectors."
  IO.println s!"Number::multiply numbered steps agree with the engine on {products} vectors."
