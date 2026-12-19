module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Control

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


def loop : NT → Env → List Node → Bool
  | .WhileStatement,_,[.terminal _,.terminal _,.production .Expression ..,.terminal _,
      .production .Statement ..] => true
  | .DoWhileStatement,_,[.terminal _,.production .Statement ..,.terminal _,.terminal _,
      .production .Expression ..,.terminal _,.terminal _] => true
  | .ForStatement,env,_ | .ForInOfStatement,env,_ => !env .Return
  | _,_,_ => false

/-- Syntax-only control-flow test for a module statement. The flag
requires all unlabelled jumps to be absorbed by a loop. A labelled
jump is checked at the module level against its actual target. -/
def shape (close : Bool) : Node → Bool
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production k _ τ ys]]] =>
    loop k τ ys &&
      ys.attach.all fun y => y.val.symbol != some .Statement || shape false y.val
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal delimiter,
        .production .LabelledItem _ _ [body@(.production .Statement ..)]]] =>
    spelling delimiter == [58] && shape close body
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..)]] =>
    shape close yes
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..),
        .terminal _,no@(.production .Statement ..)]] =>
    shape close yes && shape close no
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,.terminal _]]] => true
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _]]] =>
    shape close list
  | .production .Statement _ _ [.production k _ _ [.terminal _,.terminal _]] =>
    StatementAudit.simpleKinds.contains k || (!close && (k == .BreakStatement || k == .ContinueStatement))
  | .production .Statement _ _ [.production k _ _
      [.terminal _,.production .LabelIdentifier ..,.terminal _]] =>
    (k == .BreakStatement || k == .ContinueStatement)
  | .production .Statement _ _ [.production k ..] =>
    (StatementAudit.simpleKinds.contains k || k == .VariableStatement)
  | .production .StatementList _ _ [item@(.production .StatementListItem ..)] =>
    shape close item
  | .production .StatementList _ _
      [list@(.production .StatementList ..),item@(.production .StatementListItem ..)] =>
    shape close list && shape close item
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] =>
    shape close stmt
  | .production .StatementListItem _ _ [.production .Declaration _ _ [.production .LexicalDeclaration ..]] =>
    true
  | _ => false
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem y.property
    simp
    omega

def supported : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => shape true stmt
  | _ => false

def Compiled (r : Realm) (opts : Options) (close : Bool) (x : Node) :=
  match x.symbol with
  | some .StatementList => AtList r opts close x
  | some .StatementListItem => AtItem r opts close x
  | _ => While.Code r opts close x

end Ecma262.Runtime.ModuleCoverage.Mixed
