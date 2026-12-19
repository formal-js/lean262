module

public import Ecma262.Grammar.Lexing

@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression.Bound

/-- Any non-IdentifierPartChar terminates the flags. -/
def stop : Source → Bool
  | [] => true
  | p :: _ => !(Class.idContinue.accepts p || p == 36)

end Ecma262.Grammar.Chart.SingleExpression.Bound
