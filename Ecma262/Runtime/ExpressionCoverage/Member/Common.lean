module

public import Ecma262.Runtime.ExpressionCoverage.Typed

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def ArgsReady (ctx : Context) (x : Node) :=
  ∀ path, ∃ items, compile ctx.realm ctx.opts x path ctx.cfg false = .ok (.part (.arguments items))

def TemplateReady (ctx : Context) (x : Node) :=
  ∀ path, ∃ subs, compile ctx.realm ctx.opts x path ctx.cfg false = .ok (.template path x subs)

variable {ctx : Context} {t : Token} {sub : List Node}

/-- Arbitrarily long public property names are preserved for evaluation.
The lexical guard requires a valid decoded sequence. -/
theorem publicName (ok : Valid ctx (.token .IdentifierName t sub)) (path : List Nat) (tail : Bool) :
    ∃ units, compile ctx.realm ctx.opts (.token .IdentifierName t sub) path ctx.cfg tail =
      .ok (.part (Syntax.publicName units)) := by
  have valid := ok.here.2
  cases value : identifierCodePoints (.token .IdentifierName t sub) with
  | none =>
    simp only [ExpressionErrors.checkPrimary,value] at valid
    contradiction
  | some ps =>
    refine ⟨ps.flatMap UTF16.encode,?_⟩
    change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .IdentifierName
      (.token .IdentifierName t sub))) = _
    simp only [Syntax.token,value,Bind.bind,Except.bind,pure,Except.pure]
    unfold Syntax.publicName
    split <;> rfl

/-- A private name is already required to have a String value by
the static checks. Missing values are separated from malformed escapes. -/
theorem privateName (ok : Valid ctx (.token .PrivateIdentifier t sub)) (path : List Nat) (tail : Bool) :
    ∃ name, compile ctx.realm ctx.opts (.token .PrivateIdentifier t sub) path ctx.cfg tail =
      .ok (.part (.name name true)) := by
  have valid := ok.here.2
  cases value : identifierCodePoints (.token .PrivateIdentifier t sub) with
  | none =>
    simp only [ExpressionErrors.checkPrimary,value] at valid
    contradiction
  | some ps =>
    cases fits : fromUnits (ps.flatMap UTF16.encode) with
    | none =>
      simp only [ExpressionErrors.checkPrimary,value,fits] at valid
      contradiction
    | some name =>
      refine ⟨name,?_⟩
      change (do return ofPart (← Syntax.token ctx.realm ctx.cfg .PrivateIdentifier
        (.token .PrivateIdentifier t sub))) = _
      simp only [Syntax.token,value,fits]
      rfl

end Ecma262.Runtime.ExpressionCoverage
