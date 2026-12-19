module

public import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks.Execution
public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Base

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar SourceCode StrictMode
open Classes (strict)
open AnnexC (checked_at sequence_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {root n x y : Node} {entry : Entry} {features : Features}
    {src : Source} {k : NT} {ts : Stream} {ρ : Env} {xs : List Node}

/-- The test only examines the immediate statement forms. The initializers,
binding patterns and expression statements can themselves contain classes. -/
def declaration (x : Node) : Bool :=
  match x with
  | .production .StatementListItem _ _ [.production .Statement _ _
      [.production .VariableStatement ..]] => true
  | .production .StatementListItem _ _ [.production .Declaration _ _
      [node@(.production .LexicalDeclaration ..)]] => !StatementErrors.containsUsing node
  | _ => false

def item (x : Node) := Classes.StaticBlocks.item x || declaration x

def statements : Node → Bool
  | .production .StatementList _ _ [last] => item last
  | .production .StatementList _ _ [prior,last] => statements prior && item last
  | _ => false
termination_by x => sizeOf x
decreasing_by simp; omega

def listTest : List Node → Bool
  | [] => true
  | [list] => statements list
  | _ => false

def simple (x : Node) : Bool :=
  match x with
  | .production .ClassStaticBlock _ _ [.terminal _,.terminal _,
      .production .ClassStaticBlockBody _ _ [.production .ClassStaticBlockStatementList _ _ xs],
      .terminal _] => listTest xs
  | _ => false

def Simple (root : Node) : Prop :=
  ∀ y, Below root y → y.symbol = some .ClassStaticBlock → simple y = true

theorem absent (h : root.contains .ClassStaticBlock = false) : Simple root :=
  fun _ pos tag => False.elim (Bool.noConfusion (h.symm.trans (pos.position.contains tag)))

theorem Simple.down (h : Simple root) (loc : Within root x) : Simple x :=
  fun _ pos => h _ (loc.below pos)

structure Ready (ctx : Context) (root : Node) : Prop extends ParameterOperands.Supply ctx root where
  lexical : ∀ {ts ρ xs}, Within root (.production .LexicalDeclaration ts ρ xs) →
    StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok ()


theorem lexical_checked (ok : CheckedTree entry features src n) (loc : Within n root) :
    ∀ {ts ρ xs}, Within root (.production .LexicalDeclaration ts ρ xs) →
      StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ xs) = .ok () := by
  intro ts ρ xs pos
  obtain ⟨_,found⟩ := loc.trans pos
  have checked := ok.checks
  have complete := ok.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have stmts := checked.2.1
  unfold validStatements at stmts
  simp only [stable,complete,ite_true] at stmts
  obtain ⟨_,query⟩ := Classes.mode_at found
    (entry.origin.initial n || (entry.config features).moduleGoal || hasUseStrictDirective n) false
  have guard := checked_at stmts found query
  exact ((sequence_ok _ _).mp guard).1

theorem ready (ok : CheckedTree entry features src n) (loc : Within n root)
    (aligned : ctx.grammar = entry.config features) (ih : Smaller (strict ctx) root) :
    Ready (strict ctx) root := by
  obtain ⟨goal,args,proof⟩ := ok.syntaxTree
  have parsed : ASI.RefinedText (strict ctx).grammar goal args src n := by
    change ASI.RefinedText ctx.grammar _ _ _ _
    rw [aligned]
    exact proof
  exact ⟨ParameterOperands.supply parsed loc ih rfl,lexical_checked ok loc⟩

theorem Ready.below (h : Ready ctx root) (pos : Within root x) : Ready ctx x :=
  ⟨⟨fun _ b => h.smaller _ (pos.below b),h.strict,
    fun _ within => h.agree _ (pos.trans within),
    fun within => h.grammar (pos.trans within)⟩,fun within => h.lexical (pos.trans within)⟩

theorem Ready.patterns (h : Ready ctx root) : StatementAudit.BindingPatterns.Ready ctx root :=
  StatementAudit.BindingPatterns.Ready.of_smaller h.strict h.agree h.smaller

end Ecma262.Runtime.ExpressionCoverage.StaticSeries
