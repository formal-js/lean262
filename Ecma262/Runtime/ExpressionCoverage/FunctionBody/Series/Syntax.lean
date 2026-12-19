module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar

def item : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _ [.production k _ _ args]] =>
    match k, args with
    | .EmptyStatement, [.terminal _]
    | .DebuggerStatement, [.terminal _,.terminal _]
    | .ReturnStatement, [.terminal _,.terminal _]
    | .ExpressionStatement, [.production .Expression ..,.terminal _]
    | .ThrowStatement, [.terminal _,.production .Expression ..,.terminal _]
    | .ReturnStatement, [.terminal _,.production .Expression ..,.terminal _] => true
    | _,_ => false
  | _ => false

def items : Node → Bool
  | .production .StatementList _ _ [last] => item last
  | .production .StatementList _ _ [prior,last] => items prior && item last
  | _ => false
termination_by x => sizeOf x
decreasing_by simp; omega

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
