import Ecma262.Runtime.SourceAgreement.Localization.ForSites

namespace Ecma262.Checks.ForSites
open Grammar Runtime.SourceAgreement.Localization
open Runtime.SourceAgreement.Localization.ForSites

example : Statements.Stable .AwaitUsingDeclaration := awaitStable
example : Statements.Stable .ForStatement := classicStable
example : Statements.Stable .ForInOfStatement := forInOfStable

example (c : Config) (n m d : Nat) : Residual.Safe c n m d .ForInOfStatement :=
  safe (by decide)

example (c : Config) (w : Stream) (mem : nt ∈ [NT.AwaitUsingDeclaration,
    .ForStatement,.ForInOfStatement]) : ¬Reachable.Diverges c w nt := excludes mem

example (p : Licensed {annexB := true} .Initializer (bindArgs {annexB := true} env noIn)
    ts rest xs) (q : Licensed {annexB := true} .Initializer (bindArgs {annexB := true} env noIn)
    us tail ys) (a : t.text.map Fin.val = inWord) (b : u.text.map Fin.val = inWord)
    (eq : ts ++ t :: more = us ++ u :: other) : ts = us :=
  (NoIn.init p).unique (NoIn.init q) a b eq

private def x : Token := {text := [120]}
private def y : Token := {text := [121]}
private def inTok : Token := {text := [105,110]}
private def question : Token := {text := [63]}
private def colon : Token := {text := [58]}

/-- The conditional's middle operand has In enabled. Its last operand
uses optional property access. Neither occurrence ends the initializer. -/
private def init : Stream :=
  [{text := [61]},x,question,x,inTok,y,colon,x,{text := [63,46]},inTok]

example : NoIn.walk 0 0 false init = some (0,false) := by rfl
example : NoIn.walk 0 0 false (init ++ [inTok,y]) = none := by rfl

/-- A property named class is already complete, whereas a class keyword
may be followed by a name. -/
private def classTok : Token := {text := [99,108,97,115,115]}
example : walk true 0 .need [x,{text := [46]},classTok,y] = .stuck := by rfl
example : walk true 0 .need [classTok,y,{text := [123]},{text := [125]}] = .complete := by rfl

end Ecma262.Checks.ForSites
