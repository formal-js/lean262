module

public import Ecma262.RegExp.Reader.Escape.Base

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell
open Grammar PatternGrammar Forests

/-- Search the entire relation, even when a different valid Pattern
tree was used to initialize the RegExp. In Annex B, a successful result
can come from a first parse without named groups *or* from the second
pass after any successful first parse containing a group name. -/
def choosePattern (annex : Bool) (source : Source) (u v : Bool)
    (test : Node → Bool) (fastFuel : Nat) :
    Choice (fun tree => success annex source u v tree ∧ test tree = true) := by
  if both : u && v then
    exact .absent (by simp [success,both])
  else if bmp : annex && !(u || v) then
    simp only [success,ite_eq_right both,ite_eq_left bmp]
    match resolve (select true false false false source fastFuel
        (fun tree => !tree.contains .GroupName && test tree)) with
    | .found tree ok =>
      obtain ⟨pass,result⟩ := ok
      obtain ⟨no,hit⟩ := Bool.and_eq_true _ _ |>.mp result
      exact .found tree ⟨⟨tree,pass,by simp [show tree.contains .GroupName = false by simpa using no]⟩,hit⟩
    | .absent no =>
      have must name (h : accepted true false false false source name)
          (ok : test name = true) : name.contains .GroupName = true := by
        by_cases neg : name.contains .GroupName = true
        · exact neg
        exact False.elim <| no ⟨name,h,by simp [neg,ok]⟩
      match resolve (select true false false false source fastFuel
          (fun tree => tree.contains .GroupName)) with
      | .absent noneNamed =>
        exact .absent (by
          rintro ⟨tree,⟨first,pass,h⟩,ok⟩
          split at h
          · exact noneNamed ⟨first,pass,by assumption⟩
          · subst tree
            exact noneNamed ⟨first,pass,must _ pass ok⟩)
      | .found first named =>
        match resolve (select true false false true source fastFuel test) with
        | .found tree result =>
          exact .found tree ⟨⟨first,named.1,by rw [ite_eq_left named.2]; exact result.1⟩,result.2⟩
        | .absent noneSecond =>
          exact .absent (by
            rintro ⟨tree,⟨other,pass,h⟩,ok⟩
            split at h
            · exact noneSecond ⟨tree,h,ok⟩
            · rename_i falseName
              subst tree
              exact falseName (must _ pass ok))
  else
    simp only [success,ite_eq_right both,ite_eq_right bmp]
    exact resolve (select annex (u || v) v true source fastFuel test)

/-- First try the inexpensive representative search. Its failure to
meet the desired property does not establish that all parses fail it. -/
def matching (slots : Slots) (source : JSString) (test : Node → Bool) (fastFuel : Nat) :
    Choice (fun tree => Escape.parses slots source tree ∧ test tree = true) :=
  match totalParsePattern slots.annexB source slots.flags fastFuel with
  | ⟨none,no⟩ => .absent (fun ⟨tree,h,_⟩ => no ⟨tree,h⟩)
  | ⟨some tree,ok⟩ =>
    if hit : test tree then .found tree ⟨ok,hit⟩
    else choosePattern slots.annexB (text source (hasEitherUnicodeFlag (modeOf slots.flags)))
      (slots.flags.val.contains 117) (slots.flags.val.contains 118) test fastFuel

local instance : DecidableEq Node := sameNode

def parsedOriginal (slots : Slots) (fastFuel : Nat) :
    Decidable (Escape.parses slots slots.source slots.pattern) :=
  match matching slots slots.source (fun t => decide (t = slots.pattern)) fastFuel with
  | .found _ ok => .isTrue ((of_decide_eq_true ok.2) ▸ ok.1)
  | .absent no => .isFalse (fun h => no ⟨_,h,by simp⟩)

/-- Decide the lexical requirement at its precise body and flag spans.
There is no reliance on the first lexical derivation being unique. -/
def literal (source flags : JSString) (fastFuel : Nat) :
    Decidable (Escape.literal source flags) :=
  let body := UTF16.stringToCodePoints source
  let suffix := UTF16.stringToCodePoints flags
  let ts := input ([47] ++ body ++ [47] ++ suffix)
  let HasSpans := fun d : Parse {} .RegularExpressionLiteral [] ts =>
    bodyText (root d) = some body ∧ flagText (root d) = some suffix
  match Chart.totalParse {} .RegularExpressionLiteral [] ts fastFuel with
  | ⟨none,no⟩ => .isFalse (fun ⟨d,_⟩ => by have := no.mpr ⟨d⟩; contradiction)
  | ⟨some d,_⟩ =>
    if spans : bodyText (root d) = some body ∧ flagText (root d) = some suffix then
      .isTrue ⟨d,spans⟩
    else
      match resolve (chooseAll (Chart.totalParses {} .RegularExpressionLiteral [] ts fastFuel)
          HasSpans fun d => .ok (by unfold HasSpans; infer_instance)) with
      | .found d ok => .isTrue ⟨d,ok⟩
      | .absent no => .isFalse no

end Ecma262.RegExp.Reader.Respell
