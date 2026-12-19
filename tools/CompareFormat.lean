import Ecma262.Runtime.NumberFormatting
import Ecma262.Bytes

open Ecma262 Ecma262.Runtime.NumberFormat

def ascii (us : Units) := String.ofList (us.map (fun u => Char.ofNat u.val))

def formatRow (negative : Bool) (m : Magnitude) : List String := Id.run do
  let mut outputs := []
  let pre := sign negative m
  for d in [0,1,2,5,15,16,17,20,50,99,100] do
    outputs := ascii (pre ++ exponentialUnits m d) :: outputs
    if Number.ticks m < 10^21 * Number.scale then
      outputs := ascii (pre ++ fixedUnits m d) :: outputs
    if d > 0 then outputs := ascii (pre ++ precisionUnits m d) :: outputs
  return outputs.reverse

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut checks := 0
  let mut rows := 0
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    let head :: expected := s.trimAscii.toString.splitOn " " | throw (IO.userError "Empty row")
    let some bits := head.toNat? | throw (IO.userError "Invalid bit pattern")
    let .finite negative m := Buffer.Format.binary64.decode bits |
      throw (IO.userError "Expected finite Number")
    let outputs := formatRow negative m
    unless outputs = expected do
      throw (IO.userError s!"Mismatch on row {rows+1} for bits {bits}\n{expected}\n{outputs}")
    rows := rows + 1
    checks := checks + outputs.length
  unless rows = 1056 ∧ checks = 28424 do
    throw (IO.userError s!"Unexpected sample size {rows}, {checks} comparisons")
  IO.println s!"{checks} formatting results agree on {rows} signed inputs."
