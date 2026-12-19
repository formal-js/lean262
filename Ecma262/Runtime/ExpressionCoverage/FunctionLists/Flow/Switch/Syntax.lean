module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Paths

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

def command : Node → Bool
  | .production .Statement _ _ [.production .BreakStatement _ _ [.terminal _,.terminal _]] => true
  | x@(.production .Statement _ _ xs) => !forward .Statement xs && !isLabelledFunction x
  | _ => false

theorem plain (yes : command x = true) : isLabelledFunction x = false := by
  rw [command.eq_def] at yes
  split at yes <;> first | rfl | contradiction | simpa using (Bool.and_eq_true_iff.mp yes).2

def item (offer : Node → Bool) : Node → Bool
  | x@(.production .StatementListItem _ _ [stmt@(.production .Statement ..)]) => command stmt || offer x
  | x@(.production .StatementListItem _ _ [.production .Declaration ..]) =>
    StaticSeries.declaration x || (offer x && !StatementErrors.containsUsing x)
  | _ => false

def rows (offer : Node → Bool) : Node → Bool
  | .production .StatementList _ _ [last@(.production .StatementListItem ..)] => item offer last
  | .production .StatementList _ _ [prior@(.production .StatementList ..),last@(.production .StatementListItem ..)] =>
    rows offer prior && item offer last
  | _ => false

def caseTest (offer : Node → Bool) : Node → Bool
  | .production .CaseClause _ _ [.terminal _,.production .Expression ..,.terminal _] => true
  | .production .CaseClause _ _ [.terminal _,.production .Expression ..,.terminal _,
      ls@(.production .StatementList ..)] => rows offer ls
  | _ => false

def defaultTest (offer : Node → Bool) : Node → Bool
  | .production .DefaultClause _ _ [.terminal _,.terminal _] => true
  | .production .DefaultClause _ _ [.terminal _,.terminal _,ls@(.production .StatementList ..)] =>
      rows offer ls
  | _ => false

def clausesTest (offer : Node → Bool) : Node → Bool
  | .production .CaseClauses _ _ [x@(.production .CaseClause ..)] => caseTest offer x
  | .production .CaseClauses _ _ [prev@(.production .CaseClauses ..),x@(.production .CaseClause ..)] =>
      clausesTest offer prev && caseTest offer x
  | _ => false

def blockTest (offer : Node → Bool) : Node → Bool
  | .production .CaseBlock _ _ [.terminal _,.terminal _] =>
    true
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),.terminal _] =>
    clausesTest offer l
  | .production .CaseBlock _ _ [.terminal _,d@(.production .DefaultClause ..),.terminal _] =>
    defaultTest offer d
  | .production .CaseBlock _ _ [.terminal _,d@(.production .DefaultClause ..),r@(.production .CaseClauses ..),.terminal _] =>
    defaultTest offer d && clausesTest offer r
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),d@(.production .DefaultClause ..),.terminal _] =>
    clausesTest offer l && defaultTest offer d
  | .production .CaseBlock _ _ [.terminal _,l@(.production .CaseClauses ..),d@(.production .DefaultClause ..),r@(.production .CaseClauses ..),.terminal _] =>
    clausesTest offer l && defaultTest offer d && clausesTest offer r
  | _ => false


def test (offer : Node → Bool) (ext : Bool) : Node → Bool
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .SwitchStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,b@(.production .CaseBlock ..)]]] =>
    (Blocks.distinct b || ext) && blockTest offer b
  | _ => false

theorem notLabelled {ext : Bool} (yes : test offer ext x = true) : isLabelledFunction x = false := by
  unfold test at yes
  split at yes <;> first | contradiction | rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
