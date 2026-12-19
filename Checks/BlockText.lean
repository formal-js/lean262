import Ecma262.Grammar.BlockText

namespace Ecma262.Grammar.BlockText.Checks
open SourceCode ASI

def nested : Nat → Source
  | 0 => [59]
  | n+1 => (123 :: nested n) ++ [125]

theorem nested_balanced (n : Nat) : Balanced (nested n) := by
  induction n with
  | zero => exact .semi .nil
  | succ _ ih => exact .block .nil ih

example (entry : Entry) (features : Features) (n m : Nat) :
    ∃ tree, RefinedText (entry.config features) entry.goal []
      (nested n ++ nested m ++ [59]) tree :=
  parsed entry features (.semi ((nested_balanced n).append (nested_balanced m)))

example : ∃ tree, RefinedText {} .Script [] [] tree := parsed .script {} .nil

example : ∃ tree, RefinedText ((Entry.eval (some {callerStrict := true})).config {annexB := true})
    .Script [] [123,125,59] tree :=
  parsed (.eval (some {callerStrict := true})) {annexB := true} (.semi (.block .nil .nil))

example : ∃ tree, RefinedText (Entry.module.config {annexB := true}) .Module []
    [59,123,123,125,59,125] tree ∧ tree.span = input [59,123,123,125,59,125] :=
  parsed_span .module _ (.block (.semi .nil) (.semi (.block .nil .nil)))

example : ¬ Balanced [125,123] := fun h => h.initial rfl

example (c : Config) (xs : Source) (regexp : Bool) :
    Longest c (chooseGoal false regexp false) (125 :: xs) [125] xs :=
  longest c xs false regexp (.inr (.inr rfl)) (by simp)

end Ecma262.Grammar.BlockText.Checks
