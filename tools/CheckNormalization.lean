import Ecma262.Runtime.Normalization

open Ecma262 Ecma262.Runtime.Normalization

/-- Input is the five normalization test columns in decimal, or a half-open
range of assigned code points absent from Part 1 of the UCD suite. -/
def parsePoints (field : String) : Option (List CodePoint) :=
  (field.splitOn " ").mapM fun str => do
    let n ← str.toNat?
    if h : n < 1114112 then return ⟨n,h⟩ else none

def checkRow (columns : List (List CodePoint)) : Bool :=
  match columns with
  | [c1,c2,c3,c4,c5] =>
    [c1,c2,c3].all (fun s => normalizePoints .nfc s == c2 && normalizePoints .nfd s == c3) &&
    [c4,c5].all (fun s => normalizePoints .nfc s == c4 && normalizePoints .nfd s == c5) &&
    columns.all (fun s => normalizePoints .nfkc s == c4 && normalizePoints .nfkd s == c5)
  | _ => false

def main : IO Unit := do
  let input ← IO.getStdin
  let mut rows := 0
  let mut singletons := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let fields := line.trimAscii.toString.splitOn ";"
    match fields with
    | [lo,hi] =>
      let some a := lo.toNat? | throw (IO.userError line)
      let some b := hi.toNat? | throw (IO.userError line)
      for n in [a:b] do
        if h : n < 1114112 then
          let s : List CodePoint := [⟨n,h⟩]
          unless forms.all (fun f => normalizePoints f s == s) do
            throw (IO.userError s!"Unexpected change at code point {n}")
          singletons := singletons + 1
        else throw (IO.userError line)
    | _ =>
      let some columns := fields.mapM parsePoints | throw (IO.userError line)
      unless checkRow columns do throw (IO.userError s!"Normalization mismatch on row {rows+1} {line}")
      rows := rows + 1
  unless rows = 20171 ∧ singletons = 295235 do
    throw (IO.userError s!"Unexpected coverage {rows} rows and {singletons} singleton tests")
  IO.println s!"Unicode normalization passed {20*rows + 4*singletons} checks on {rows} rows and {singletons} other assigned code points."
