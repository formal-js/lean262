module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.CaseBlock

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}

def atomicStatement (m : Mode) : Node → Bool
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,.terminal _]]] => true
  | .production .Statement _ _ [.production k _ _ [.terminal _,.terminal _]] =>
    StatementAudit.simpleKinds.contains k ||
      ((k == .BreakStatement && !m.blockBreak) || (k == .ContinueStatement && !m.blockContinue))
  | .production .Statement _ _ [.production k _ _
      [.terminal _,.production .LabelIdentifier ..,.terminal _]] =>
    (k == .BreakStatement || k == .ContinueStatement)
  | .production .Statement _ _ [.production k ..] =>
    (StatementAudit.simpleKinds.contains k || k == .VariableStatement)
  | .production .StatementListItem _ _ [.production .Declaration _ _ [.production .LexicalDeclaration ..]] =>
    true
  | _ => false

/-- Recursive on the real restored children. The same context is passed
to catch and finally. A switch opens only the break context. An
iteration opens both the break and continue contexts. -/
def shape (m : Mode) : Node → Bool
  | .production .Statement _ _ [.production .TryStatement _ _ ys] =>
    ys.attach.all fun y => !arm y.val || shape m y.val
  | .production .Catch _ _ ys | .production .Finally _ _ ys =>
    ys.attach.all fun y => y.val.symbol != some .Block || shape m y.val
  | .production .Block _ _ [.terminal _,.terminal _] => true
  | .production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _] =>
    shape m list
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [sw@(.production .SwitchStatement ..)]] =>
    switchTest sw && (bodies sw).attach.all fun p => shape (underSwitch m) p.val
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production k _ τ ys]]] =>
    loop k τ ys &&
      ys.attach.all fun y => y.val.symbol != some .Statement || shape iteration y.val
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal delimiter,
        .production .LabelledItem _ _ [body@(.production .Statement ..)]]] =>
    spelling delimiter == [58] && shape m body
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..)]] =>
    shape m yes
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,yes@(.production .Statement ..),
        .terminal _,no@(.production .Statement ..)]] =>
    shape m yes && shape m no
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _]]] =>
    shape m list
  | .production .StatementList _ _ [item@(.production .StatementListItem ..)] =>
    shape m item
  | .production .StatementList _ _
      [list@(.production .StatementList ..),item@(.production .StatementListItem ..)] =>
    shape m list && shape m item
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] =>
    shape m stmt
  | x => atomicStatement m x
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem y.property
    try have h := (member p.property).2.2; simp at h
    simp
    omega

def supported : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => shape top stmt
  | _ => false

def Compiled (r : Realm) (opts : Options) (m : Mode) (x : Node) :=
  match x.symbol with
  | some .Block => Arm r opts m x
  | some .Catch => Catch r opts m x
  | some .Finally => Finally r opts m x
  | some .StatementListItem => Item r opts m x
  | some .StatementList => Items r opts m x
  | _ => Code r opts m x

theorem atomic (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n x)
    (test : atomicStatement m x = true) : Compiled r opts m x := by
  unfold atomicStatement at test
  split at test
  · apply empty ok
    exact pos.trans ⟨[0,0],rfl⟩
  · simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with simpleKind|kind
    · apply simple ok _ supply simpleKind
      exact pos.trans ⟨[0],rfl⟩
    · exact jump kind
  · simp only [Bool.or_eq_true,beq_iff_eq] at test
    apply named ok _ test
    exact pos.trans ⟨[0,1],rfl⟩
  · simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at test
    rcases test with simpleKind|rfl
    · apply simple ok _ supply simpleKind
      exact pos.trans ⟨[0],rfl⟩
    · apply varStmt ok _ supply
      exact pos.trans ⟨[0],rfl⟩
  · apply declaration ok _ supply
    exact pos.trans ⟨[0,0],rfl⟩
  · contradiction

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
