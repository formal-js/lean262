module

public import Ecma262.Grammar.ASI
public import Ecma262.Grammar.Refinement

@[expose] public section

namespace Ecma262.Grammar

/-- Lexing, derivation and supplemental syntax are tied to the same
source. The ASI witness covers both explicit and virtual punctuation.
Validation of early errors is separate. -/
inductive TextDerivation (c : Config) (goal : NT) (args : List Argument)
    (source : Source) : Node → Prop where
  | asi (derived : ASI.Text c goal args source tree) : TextDerivation c goal args source tree

/-- A sufficient condition for rejecting an input even before implementing
the other cases of automatic semicolon insertion. No choice of lexical
goals and no insertion of semicolons at token boundaries could parse it.
A missing derivation by itself is never converted into an error. -/
inductive AddSemicolons : Stream → Stream → Prop where
  | nil : AddSemicolons [] []
  | next (rest : AddSemicolons xs ys) : AddSemicolons (t :: xs) (t :: ys)
  | insert (semi : t.text = [59]) (rest : AddSemicolons xs ys) :
      AddSemicolons xs (t :: ys)

def cannotParse (c : Config) (goal : NT) (args : List Argument) (source : Source) : Prop :=
  ∀ gs ts tokens, Scan c (goal == .Script || goal == .Module) [] gs source ts → AddSemicolons ts tokens →
    ¬ Nonempty (Parse c goal args tokens)

theorem AddSemicolons.refl (ts : Stream) : AddSemicolons ts ts := by
  induction ts with
  | nil => exact .nil
  | cons _ _ ih => exact .next ih

theorem TextDerivation.excludes_rejection (p : TextDerivation c goal args source tree) :
    ¬ cannotParse c goal args source := by
  cases p with
  | asi derived =>
    cases derived with
    | parsed lex parse steps _ =>
      exact fun bad => bad _ _ _ lex.scan
        (steps.weaken .nil (fun h => .next h) (fun h => .insert rfl h)) ⟨parse⟩

def nativeName (tree : Node) : Units :=
  let names := (tree.children.drop 1).takeWhile fun n =>
    n.symbol == some .NativeFunctionAccessor || n.symbol == some .PropertyName
  (sourceText (names.flatMap Node.span)).flatMap UTF16.encode

def NativeRepresentation (initial : Option JSString) (text : JSString) : Prop :=
  ∃ c tree, TextDerivation c .NativeFunction [] (UTF16.stringToCodePoints text) tree ∧
    ∀ name, initial = some name → nativeName tree = name.val

end Ecma262.Grammar
