import Checks.EnvironmentRecords
import Ecma262.Runtime.IdentifierReference.Keywords
import Ecma262.Runtime.IdentifierReference.Long

namespace Checks.IdentifierReference
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IdentifierReference
open Ecma262.Grammar Ecma262.Runtime.EnvironmentRecords

/-- Even an uninitialized binding is a successful reference result. -/
theorem named_before_initialization {d : Declarative} {i : EnvId} {n : JSString} {h : Heap}
    {ctx : ExecutionContext} {us : Units} (fits : fromUnits us = some n)
    (head : h.contexts.head? = some ctx) (start : ctx.lexical = some i)
    (entry : h.envs i = some (.declarative d)) (outer : Chain h d.outer xs)
    (waiting : d.bindings n = some ⟨k,none⟩) (δ : Dispatch) (strict : Bool) :
    Runs δ h ((Syntax.identifierExpr strict us).eval r) h (.ok (.ref ⟨.binding i n,strict⟩)) ∧
    Runs δ h (getBindingValue i n strict) h (.error (.fault .referenceError)) := by
  have pair := Checks.EnvironmentRecords.shadow_before_initialization
    entry outer waiting δ ctx.realm strict
  exact ⟨(reference strict fits _).mpr (resolve_iff.mpr
    ⟨ctx,i,head,start,identifier_iff.mp pair.1⟩),pair.2⟩

theorem await_in_strict_script (r : Realm) (t : Token)
    (word : t.text = [97,119,97,105,116]) :
    Syntax.translate r {strict := true} false (root (awaitParse {strict := true} word)) =
      .ok (.expression (Syntax.identifierExpr true [97,119,97,105,116])) :=
  await_translation _ r false word

theorem yield_in_strict_script (r : Realm) (t : Token)
    (word : t.text = [121,105,101,108,100]) :
    Syntax.translate r {strict := true} false (root (yieldParse {strict := true} word)) =
      .error .syntaxError :=
  yield_translation _ r false word

theorem boundary (c : Config) (r : Realm) :
    ∃ (t : Token) (d : Parse c .IdentifierReference [] [t]),
      validIdentifier c.strict c.moduleGoal (root d) = true ∧
      (t.text.flatMap UTF16.encode).length = 2^53 ∧
      ExpressionErrors.checkPrimary c.strict c.moduleGoal false (root d) = .error .stringLimit ∧
      Syntax.translate r c false (root d) =
        .ok (.expression (Syntax.identifierExpr c.strict (t.text.flatMap UTF16.encode))) ∧
      ∀ δ h h' out, ¬ Runs δ h ((Syntax.identifierExpr c.strict
        (t.text.flatMap UTF16.encode)).eval r) h' out := overflow c r _ (Nat.le_refl _)

end Checks.IdentifierReference
