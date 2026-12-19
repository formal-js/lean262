module

public import Ecma262.Runtime.Object
public import Ecma262.Runtime.ParseIntPolicy

@[expose] public section

namespace Ecma262.Runtime.ParseGlobals
open NumericText

def trimStart (s : JSString) : Units := s.val.dropWhile fun u => white u.val

/-- Search prefix lengths in descending order, retaining the length together
with the parsed result. The bound is the number of input code points. -/
def longestDecimal (up : Choice) (xs : List Nat) : Nat → Option (Nat × Number)
  | 0 => none
  | n+1 =>
    match decimalNumber up (xs.take (n+1)) with
    | some x => some (n+1,x)
    | none => longestDecimal up xs n

theorem longestDecimal_none (up : Choice) (xs : List Nat) (n : Nat) :
    longestDecimal up xs n = none ↔
      ∀ k, 0 < k → k ≤ n → decimalNumber up (xs.take k) = none := by
  induction n with
  | zero =>
    constructor
    · intro _ k pos le; omega
    · intro _; rfl
  | succ n ih =>
    rw [longestDecimal]
    cases h : decimalNumber up (xs.take (n+1)) with
    | none =>
      constructor
      · intro result k pos le
        by_cases eq : k = n+1
        · exact eq ▸ h
        · exact ih.mp result k pos (by omega)
      · exact fun all => ih.mpr (fun k pos le => all k pos (by omega))
    | some x =>
      constructor
      · intro bad; contradiction
      · intro all
        have := all (n+1) (by omega) (by omega)
        rw [h] at this; contradiction

theorem longestDecimal_some (up : Choice) (xs : List Nat) (n k : Nat) (x : Number)
    (found : longestDecimal up xs n = some (k,x)) :
    0 < k ∧ k ≤ n ∧ decimalNumber up (xs.take k) = some x ∧
      ∀ j, k < j → j ≤ n → decimalNumber up (xs.take j) = none := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [longestDecimal] at found
    cases h : decimalNumber up (xs.take (n+1)) with
    | none =>
      rw [h] at found
      obtain ⟨pos,le,parsed,maximal⟩ := ih found
      refine ⟨pos,by omega,parsed,?_⟩
      intro j lo hi
      by_cases eq : j = n+1
      · exact eq ▸ h
      · exact maximal j lo (by omega)
    | some y =>
      rw [h] at found
      cases found
      exact ⟨by omega,by omega,h,fun j lo hi => by omega⟩

def parseFloatString (up : Choice) (s : JSString) : Number :=
  let xs := (UTF16.scan (trimStart s)).map (fun r => r.point.val)
  match longestDecimal up xs xs.length with
  | some (_,n) => n
  | none => .nan

def parseFloat (r : Realm) (s : Value) : Program Value := do
  let input ← interpret (toJSString r.options s)
  return .number (parseFloatString r.options.roundUp input)

/-- Process the prefix after taking the optional sign. Only zero and
sixteen permit skipping a leading 0x or 0X. -/
def selectRadix (radix : Int) (xs : List Nat) : Option (Radix × List Nat) := do
  if radix = 0 ∨ radix = 16 then
    if let 48 :: ch :: rest := xs then
      if ch = 88 ∨ ch = 120 then return (⟨16,by decide⟩,rest)
  if radix = 0 then return (decimal,xs)
  if h : 2 ≤ radix ∧ radix ≤ 36 then return (⟨radix.toNat,by omega⟩,xs)
  return ← none

def integerValue (radix : Radix) (digits : List Nat) : Nat :=
  digits.foldl (fun acc ch => acc * radix.val + digitValue ch) 0

def mathInt (policy : ParseIntPolicy) (radix : Radix) (digits : List Nat) : Int :=
  let exactValue := integerValue radix digits
  if h : radix.val ∉ [2,4,8,10,16,32] then policy.otherInteger ⟨radix,h⟩ digits exactValue
  else if radix.val = 10 then
    let significant := digits.dropWhile (· == 48)
    if significant.length > 20 && policy.zeroAfterTwenty digits then
      Int.ofNat (integerValue decimal (significant.take 20) * 10^(significant.length-20))
    else exactValue
  else exactValue

theorem power_radix_exact (policy : ParseIntPolicy) (radix : Radix) (digits : List Nat)
    (base : radix.val ∈ [2,4,8,16,32]) :
    mathInt policy radix digits = Int.ofNat (integerValue radix digits) := by
  have member : radix.val ∈ [2,4,8,10,16,32] := by simp at *; grind
  have ne : radix.val ≠ 10 := by simp at base; omega
  simp [mathInt,member,ne]

theorem short_decimal_exact (policy : ParseIntPolicy) (digits : List Nat)
    (short : (digits.dropWhile (· == 48)).length ≤ 20) :
    mathInt policy decimal digits = Int.ofNat (integerValue decimal digits) := by
  simp [mathInt,decimal,Nat.not_lt.mpr short]

theorem default_exact (radix : Radix) (digits : List Nat) :
    mathInt {} radix digits = Int.ofNat (integerValue radix digits) := by
  simp [mathInt]

def parseInteger (policy : ParseIntPolicy) (xs : List Nat) (radix : Int) :
    Option (Bool × Int) := do
  let (negative,body) := sign xs
  let (base,rest) ← selectRadix radix body
  let digits := rest.takeWhile (fun ch => digitValue ch < base.val)
  if digits.isEmpty then return ← none
  return (negative,mathInt policy base digits)

def parseIntString (policy : ParseIntPolicy) (s : JSString) (radix : Int) : Number :=
  match parseInteger policy ((trimStart s).map Fin.val) radix with
  | none => .nan
  | some (negative,n) =>
    if negative && n = 0 then .negZero else Number.ofInt (if negative then -n else n)

def parseInt (r : Realm) (s radix : Value) : Program Value := do
  let input ← interpret (toJSString r.options s)
  let base ← interpret (toInt32 r.options radix)
  return .number (parseIntString r.parseIntPolicy input base.intForBits)

end Ecma262.Runtime.ParseGlobals
