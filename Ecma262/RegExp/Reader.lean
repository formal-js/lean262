module

public import Ecma262.RegExp.Reader.Complete
public import Ecma262.Grammar.RegExpLiteral

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

/-- The two-pass BMP grammar first parses with named references
disabled. Only an actual GroupName in a successful first parse enables
the second pass. -/
def interpretPasses {ε : Type}
    (pass : (annex unicode sets named : Bool) → (source : Source) → Nat →
      Except ε (Answer (Pass annex unicode sets named source)))
    (annex : Bool) (source : Source) (u v : Bool) (fuel : Nat) :
    Except ε {tree : Option Node // ParsePattern annex source u v tree} := do
  if both : u && v then
    return ⟨none,by simp [ParsePattern,success,both]⟩
  else if legacy : annex && !(u || v) then
    match ← pass true false false false source fuel with
    | ⟨none,no⟩ => return ⟨none,by
        rintro ⟨tree,ok⟩
        rw [success,ite_eq_right both,ite_eq_left legacy] at ok
        obtain ⟨first,parsed,_⟩ := ok
        exact no ⟨first,parsed⟩⟩
    | ⟨some first,ok⟩ =>
      if named : first.contains .GroupName then
        match ← pass true false false true source fuel with
        | ⟨some tree,again⟩ =>
          return ⟨some tree,by
            rw [ParsePattern,success,ite_eq_right both,ite_eq_left legacy]
            exact ⟨first,ok,by rw [ite_eq_left named]; exact again⟩⟩
        | ⟨none,no⟩ =>
          match Forests.resolve (Forests.unnamedFirst source fuel ok named) with
          | .found other valid =>
            return ⟨some other,by
              rw [ParsePattern,success,ite_eq_right both,ite_eq_left legacy]
              refine ⟨other,valid.1,?_⟩
              rw [ite_eq_right (by simpa using valid.2)]⟩
          | .absent allNamed =>
            return ⟨none,by
              rintro ⟨tree,result⟩
              rw [success,ite_eq_right both,ite_eq_left legacy] at result
              obtain ⟨other,valid,second⟩ := result
              split at second
              · exact no ⟨tree,second⟩
              · rename_i unnamed
                exact allNamed ⟨other,valid,by simpa using unnamed⟩⟩
      else
        return ⟨some first,by
          rw [ParsePattern,success,ite_eq_right both,ite_eq_left legacy]
          exact ⟨first,ok,by rw [ite_eq_right named]⟩⟩
  else
    match ← pass annex (u || v) v true source fuel with
    | ⟨some tree,ok⟩ =>
      return ⟨some tree,by rw [ParsePattern,success,ite_eq_right both,ite_eq_right legacy]; exact ok⟩
    | ⟨none,no⟩ => return ⟨none,by
        rintro ⟨tree,ok⟩
        rw [success,ite_eq_right both,ite_eq_right legacy] at ok
        exact no ⟨tree,ok⟩⟩

def decidePattern (annex : Bool) (source : Source) (u v : Bool) (fuel : Nat) :
    Except Chart.CheckFailure {tree : Option Node // ParsePattern annex source u v tree} :=
  interpretPasses completePass annex source u v fuel

/-- Total ParsePattern, with no search failure case. The chart and
priority optimizations only determine which valid witness is returned. -/
def totalRead (annex : Bool) (source : Source) (u v : Bool) (fastFuel : Nat := 200000) :
    {tree : Option Node // ParsePattern annex source u v tree} :=
  Forests.resolve (interpretPasses totalPass annex source u v fastFuel)

def totalParsePattern (annexB : Bool) (s flags : JSString) (fastFuel : Nat := 200000) :
    {tree : Option Node // ParsePattern annexB
      (text s (hasEitherUnicodeFlag (modeOf flags)))
      (flags.val.contains 117) (flags.val.contains 118) tree} :=
  totalRead annexB (text s (hasEitherUnicodeFlag (modeOf flags)))
    (flags.val.contains 117) (flags.val.contains 118) fastFuel

/-- The public reader preserves the error type used by literal parsing.
Only chart diagnostics can now escape from the pattern search. -/
def read (annex : Bool) (source : Source) (u v : Bool) (fuel : Nat) :
    Except Failure {tree : Option Node // ParsePattern annex source u v tree} :=
  (decidePattern annex source u v fuel).mapError Failure.chart

def parsePattern (annexB : Bool) (s flags : JSString) (fuel : Nat) :
    Except Failure {tree : Option Node // ParsePattern annexB
      (text s (hasEitherUnicodeFlag (modeOf flags)))
      (flags.val.contains 117) (flags.val.contains 118) tree} :=
  read annexB (text s (hasEitherUnicodeFlag (modeOf flags)))
    (flags.val.contains 117) (flags.val.contains 118) fuel

/-- Read the literal's two original source spans. Unicode mode retains
the source code points, even when these contain individual surrogates. -/
def validateLiteral
    (parse : (annex : Bool) → (source : Source) → (u v : Bool) → Nat →
      Except Failure {tree : Option Node // ParsePattern annex source u v tree})
    (annexB : Bool) (literal : Node) (fuel : Nat) :
    Except Failure (PLift (isValidRegularExpressionLiteral annexB literal) ⊕
      PLift (literalEarlyError annexB literal)) := do
  match matched : literalText literal with
  | none => throw .malformedLiteral
  | some (body,flags) =>
    if ok : literalFlagsValid flags then
      if fits : patternInRange body flags then
        let u := flags.contains 117
        let v := flags.contains 118
        match ← parse annexB (literalPatternText body u v) u v fuel with
        | ⟨none,no⟩ => return .inr ⟨⟨body,flags,matched,.inr ⟨fits,no⟩⟩⟩
        | ⟨some tree,yes⟩ => return .inl ⟨⟨body,flags,matched,ok,tree,fits,yes⟩⟩
      else throw .stringLimit
    else return .inr ⟨⟨body,flags,matched,.inl (Bool.eq_false_iff.mpr ok)⟩⟩

def literalValid := validateLiteral read

/-- A diagnostic indicates malformed input or an out-of-domain
CodePointsToString. Neither is a grammar rejection. -/
def totalLiteralValid (annexB : Bool) (literal : Node) (fastFuel : Nat := 200000) :=
  validateLiteral (fun a s u v n => .ok (totalRead a s u v n)) annexB literal fastFuel

end Ecma262.RegExp.Reader
