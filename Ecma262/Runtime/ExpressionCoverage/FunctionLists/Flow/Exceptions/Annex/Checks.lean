module

public import Ecma262.Runtime.CheckedTree
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Syntax

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
open Grammar SourceCode StrictMode
open AnnexC (checked_at sequence_ok)

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root n x : Node} {entry : Entry} {features : Features} {src : Source}

/-- This flag is independent of strictness. It is enabled either by
the browser realm or by the particular host's catch-variable option. -/
def enabled (ctx : Context) := ctx.realm.browser || ctx.opts.legacyCatchVar

def Checked (ctx : Context) (root : Node) :=
  ∀ {ts ρ xs}, Within root (.production .Catch ts ρ xs) →
    StatementErrors.checkCatch (ctx.realm.browser || ctx.opts.legacyCatchVar)
      (.production .Catch ts ρ xs) = .ok ()

theorem Checked.down (h : Checked ctx root) (loc : Within root x) : Checked ctx x :=
  fun pos => h (loc.trans pos)

theorem Checked.strict (h : Checked ctx root) : Checked (Classes.strict ctx) root := h

theorem checked_at_source (ok : CheckedTree entry features src n) (loc : Within n root)
    (same : features.catchVariables = enabled ctx) : Checked ctx root := by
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
  change StatementErrors.checkCatch (enabled ctx) _ = _
  rw [←same]
  exact ((sequence_ok _ _).mp guard).1

theorem checked (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n)
    (loc : Within n root) : Checked ctx root :=
  checked_at_source ok loc rfl

/-- Only the direct identifier production qualifies. An object or array
pattern binding a single name remains subject to the normal restriction. -/
def simple (dup : Bool) : Node → Bool
  | x@(.production .Catch _ _ [.terminal _,.terminal _,
      .production .CatchParameter _ _ [.production .BindingIdentifier ..],.terminal _,body]) =>
    blockTest dup body && (match StatementErrors.checkCatch true x with
      | .ok () => true
      | _ => false)
  | _ => false

def extra (dup : Bool) : Node → Bool
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c@(.production .Catch ..)]] =>
    blockTest dup body && simple dup c
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c,f]] =>
    blockTest dup body && simple dup c && finallyTest dup f
  | _ => false

/-- The syntax test alone does not enable Annex B. Compilation also
requires the actual host-mode catch checks recovered from acceptance. -/
def testWith (dup : Bool) (x : Node) := Exceptions.testWith dup x || extra dup x

abbrev test := testWith false

theorem old (yes : Exceptions.testWith dup x = true) : testWith dup x = true := Bool.or_eq_true_iff.mpr (.inl yes)

theorem notLabelled (yes : testWith dup x = true) : isLabelledFunction x = false := by
  rcases Bool.or_eq_true_iff.mp yes with ordinary|added
  · exact Exceptions.notLabelled ordinary
  unfold extra at added
  split at added <;> first | contradiction | rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
