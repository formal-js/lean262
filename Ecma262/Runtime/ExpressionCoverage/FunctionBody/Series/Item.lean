module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Syntax
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Compiler
public import Ecma262.Runtime.StatementAudit.Action

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar ScriptSyntax LoopAudit
open StatementAudit (Action)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {x : Node} {ts us ws : Grammar.Stream} {ρ σ τ : Env}
    {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {k : NT} {xs : List Node} {run : IR.Stmt}

/-- Expression statements and throws never put their operands in tail
position. Empty and debugger statements have no operand. -/
private theorem action (a : Action r opts cfg path k xs run) :
    compile r opts (.production k ts ρ xs) path cfg tail = .ok (.body {code := run}) := by
  have h := a.compiled (ts := ts) (ρ := ρ)
  cases a <;> cases tail <;> exact h

private theorem wrap
    (done : compile r opts x (0::0::path) cfg tail = .ok (.body {code := run})) :
    compile r opts (.production .StatementListItem ts ρ [.production .Statement us σ [x]])
      path cfg tail = .ok (.body {code := run}) := by
  cases tail <;> exact pass .item (pass .stmt done)

/-- A return operand receives the full incoming tail flag. The selected
return statement also preserves the grammar's Yield and Await flags,
which decide whether to await the return value. -/
theorem item_compiled (p : Input ctx .StatementListItem x) (test : item x = true)
    (expr : ∀ y, Below x y → Input ctx .Expression y → Typed ctx y)
    (path : List Nat) (tail : Bool) :
    ∃ run : IR.Stmt, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body {code := run}) := by
  unfold item at test
  split at test <;> try contradiction
  rename_i a ρ b σ k ts τ args
  have leaf := sub (sub p (by decide) (.head _)) (by decide) (.head _)
  have pos : Within (.production .StatementListItem a ρ [.production .Statement b σ
      [.production k ts τ args]]) (.production k ts τ args) := ⟨[0,0],rfl⟩
  split at test
  · exact ⟨_,wrap (action .empty)⟩
  · exact ⟨_,wrap (action .debugger)⟩
  · exact ⟨_,wrap bare_statement⟩
  · have input := sub leaf (by decide) (.head _)
    obtain ⟨_,done,_⟩ := expr _ (pos.child (.head _)) input (0::0::0::path) false
    exact ⟨_,wrap (action (.expr done))⟩
  · have input := sub leaf (by decide) (.tail _ (.head _))
    obtain ⟨_,done,_⟩ := expr _ (pos.child (.tail _ (.head _))) input (1::0::0::path) false
    exact ⟨_,wrap (action (.thrown done))⟩
  · have input := sub leaf (by decide) (.tail _ (.head _))
    obtain ⟨_,done,_⟩ := expr _ (pos.child (.tail _ (.head _))) input (1::0::0::path) tail
    exact ⟨_,wrap (value_statement done)⟩
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
