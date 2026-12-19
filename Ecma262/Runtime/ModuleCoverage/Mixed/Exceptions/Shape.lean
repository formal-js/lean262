module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Try

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


def arm (x : Node) : Bool := [some NT.Block,some NT.Catch,some NT.Finally].contains x.symbol

/-- Recursive on the real restored children. The same context is passed
to catch and finally. Only iteration clauses open the jump context, and
switch clauses have their own independent test for unlabelled break. -/
def shape (close : Bool) : Node → Bool
  | .production .Statement _ _ [.production .TryStatement _ _ ys] =>
    ys.attach.all fun y => !arm y.val || shape close y.val
  | .production .Catch _ _ ys | .production .Finally _ _ ys =>
    ys.attach.all fun y => y.val.symbol != some .Block || shape close y.val
  | .production .Block _ _ [.terminal _,.terminal _] => true
  | .production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _] =>
    shape close list
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [sw@(.production .SwitchStatement ..)]] => Switch.switchTest sw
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
      [.production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _]]] =>
    shape close list
  | .production .StatementList _ _ [item@(.production .StatementListItem ..)] =>
    shape close item
  | .production .StatementList _ _
      [list@(.production .StatementList ..),item@(.production .StatementListItem ..)] =>
    shape close list && shape close item
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] =>
    shape close stmt
  | x => !arm x && Mixed.shape close x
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
  | some .Block => Arm r opts close x
  | some .Catch => Catch r opts close x
  | some .Finally => Finally r opts close x
  | _ => Mixed.Compiled r opts close x

theorem fallback (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x)
    (test : (!arm x && Mixed.shape close x) = true) :
    Compiled r opts close x := by
  obtain ⟨out,yes⟩ := Bool.and_eq_true_iff.mp test
  unfold arm at out
  unfold Compiled
  split <;> first | exact Mixed.compiled ok supply pos yes | rename_i h; rw [h] at out; contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
