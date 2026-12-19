module

public import Ecma262.Runtime.ModuleCoverage.While.Control

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.While
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


/-- Pure syntax test. At the top level require a while or do-while loop,
possibly under multiple labels. At any depth the body can itself be a
loop, a labelled statement, a conditional, a jump, or a block with a
mix of declarations and statements. Operand validity is separate. -/
def shape (outer : Bool) : Node → Bool
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production .WhileStatement _ _
        [.terminal _,.terminal _,.production .Expression ..,.terminal _,
          body@(.production .Statement ..)]]]] => shape false body
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production .DoWhileStatement _ _
        [.terminal _,body@(.production .Statement ..),.terminal _,.terminal _,.production .Expression ..,
          .terminal _,.terminal _]]]] => shape false body
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal delimiter,
        .production .LabelledItem _ _ [body@(.production .Statement ..)]]] =>
    spelling delimiter == [58] && shape outer body
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..)]] =>
    !outer && shape false yes
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..),
        .terminal _,no@(.production .Statement ..)]] =>
    !outer && shape false yes && shape false no
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,.terminal _]]] => !outer
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _]]] =>
    !outer && shape false list
  | .production .Statement _ _ [.production k _ _ [.terminal _,.terminal _]] =>
    !outer && (StatementAudit.simpleKinds.contains k || k == .BreakStatement || k == .ContinueStatement)
  | .production .Statement _ _ [.production k _ _
      [.terminal _,.production .LabelIdentifier ..,.terminal _]] =>
    !outer && (k == .BreakStatement || k == .ContinueStatement)
  | .production .Statement _ _ [.production k ..] =>
    !outer && (StatementAudit.simpleKinds.contains k || k == .VariableStatement)
  | .production .StatementList _ _ [item@(.production .StatementListItem ..)] =>
    !outer && shape false item
  | .production .StatementList _ _
      [list@(.production .StatementList ..),item@(.production .StatementListItem ..)] =>
    !outer && shape false list && shape false item
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] =>
    !outer && shape false stmt
  | .production .StatementListItem _ _ [.production .Declaration _ _ [.production .LexicalDeclaration ..]] =>
    !outer
  | _ => false
termination_by x => sizeOf x
decreasing_by all_goals subst_vars; simp <;> omega

def supported : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => shape true stmt
  | _ => false

def Compiled (r : Realm) (opts : Options) (outer : Bool) (x : Node) :=
  match x.symbol with
  | some .StatementList => Items r opts x
  | some .StatementListItem => Item r opts x
  | _ => Code r opts outer x

end Ecma262.Runtime.ModuleCoverage.While
