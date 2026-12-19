module

public import Ecma262.Grammar.CaseMapping
public import Ecma262.Runtime.StringMethods

@[expose] public section

namespace Ecma262.Runtime
namespace DefaultCase
open Grammar.CaseMapping

/-- Unicode 18 §3.13.1, Table 3-17. The repetition of Case_Ignorable is
possessive. Even when a character is both Cased and Case_Ignorable, its
Cased value must not be consulted while skipping that sequence. -/
def nearestCased : List CodePoint → Bool
  | [] => false
  | p :: ps => if caseIgnorable p then nearestCased ps else cased p

def advance (previous : Bool) (p : CodePoint) : Bool :=
  if caseIgnorable p then previous else cased p

def lowerAt (previous : Bool) (p : CodePoint) (following : List CodePoint) : List CodePoint :=
  if p == capitalSigma && previous && !nearestCased following then finalSigma
  else lower p

/-- Only the original input determines the two contexts. The left one
is carried forward, while a capital sigma may look ahead on the right. -/
def lowerFrom (previous : Bool) : List CodePoint → List CodePoint
  | [] => []
  | p :: ps => lowerAt previous p ps ++ lowerFrom (advance previous p) ps

def lowerUnits (s : JSString) : Units :=
  (lowerFrom false (UTF16.stringToCodePoints s)).flatMap UTF16.encode

def upperUnits (s : JSString) : Units :=
  ((UTF16.stringToCodePoints s).flatMap upper).flatMap UTF16.encode

theorem advance_context (xs prior : List CodePoint) :
    xs.foldl advance (nearestCased prior) = nearestCased (xs.reverse ++ prior) := by
  induction xs generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc]
    exact ih (p :: prior)

theorem reverse_context (prefixText : List CodePoint) :
    prefixText.foldl advance false = nearestCased prefixText.reverse := by
  simpa only [List.append_nil,nearestCased] using advance_context prefixText []

/-- An equivalent pointwise specification, using the original context on
both sides of each input character. -/
def lowerByContext (prior : List CodePoint) : List CodePoint → List CodePoint
  | [] => []
  | p :: ps =>
    lowerAt (nearestCased prior.reverse) p ps ++ lowerByContext (prior ++ [p]) ps

theorem lowerFrom_correct (xs prior : List CodePoint) :
    lowerFrom (prior.foldl advance false) xs = lowerByContext prior xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    rw [lowerFrom,lowerByContext,← reverse_context,← ih]
    rw [List.foldl_append]
    rfl

end DefaultCase

def toLowerCase (r : Realm) (recv : Value) : Program Value := do
  let s ← StringFn.coerce r recv
  return .string (← buildString (DefaultCase.lowerUnits s))

def toUpperCase (r : Realm) (recv : Value) : Program Value := do
  let s ← StringFn.coerce r recv
  return .string (← buildString (DefaultCase.upperUnits s))

end Ecma262.Runtime
