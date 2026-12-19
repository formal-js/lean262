module

public import Ecma262.Runtime.IdentifierReference

@[expose] public section

namespace Ecma262.Runtime.IdentifierReference
open Grammar JSONScript

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {t : Token} {c : Config}

theorem reserved_small (name : List Nat)
    (reserved : name ∈ ReservedWord ∨ name ∈ strictReserved) : name.length ≤ 10 := by
  have limit : (ReservedWord ++ strictReserved).all (fun a => decide (a.length ≤ 10)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp limit _ (List.mem_append.mpr reserved))

theorem not_reserved (name : List Nat) (large : 10 < name.length) :
    name ∉ ReservedWord ∧ name ∉ strictReserved := by
  exact ⟨fun h => Nat.not_lt.mpr (reserved_small _ (.inl h)) large,
    fun h => Nat.not_lt.mpr (reserved_small _ (.inr h)) large⟩

def parse (p : Parse c .IdentifierName [] (input t.text)) (large : 10 < t.text.length) :
    Parse c .IdentifierReference [] [t] := by
  refine .call (part := [t]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .call (part := [t]) (ts := []) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (Build.lexical p _) .done) ?_ .done
  have ok := (not_reserved (t.text.map Fin.val) (by simpa)).1
  simp [Condition.holds,spelling,ok]

def named (t : Token) (nodes : List Node) : Node :=
  .production .IdentifierReference [t] (fun _ => false)
    [.production .Identifier [t] (fun _ => false) [.token .IdentifierName t nodes]]

theorem root_name (p : Parse c .IdentifierName [] (input t.text)) (large : 10 < t.text.length) :
    root (parse p large) = named t [root p] := by
  change named t (Build.lexical p (fun _ => false)).forest = _
  rw [Build.lexical_forest]

theorem long_valid (c : Config) {u : Node}
    (decoded : identifierCodePoints (.token .IdentifierName t [u]) = some t.text)
    (large : 10 < t.text.length) :
    validIdentifier c.strict c.moduleGoal (named t [u]) = true ∧
      identifierCodePoints (named t [u]) = some t.text := by
  have read : identifierCodePoints (named t [u]) = some t.text := by
    let layer := fun ps : Option Source => (do return (← [ps].mapM id).flatten : Option Source)
    change layer (layer (identifierCodePoints (.token .IdentifierName t [u]))) = _
    rw [decoded]
    simp [layer]
  refine ⟨?_,read⟩
  have eq : 10 < (t.text.map Fin.val).length := by simpa
  obtain ⟨ok,strict⟩ := not_reserved _ eq
  have short (s : List Nat) (h : s.length ≤ 10) : (t.text.map Fin.val == s) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro same
    rw [same] at eq
    omega
  unfold named at *
  simp [validIdentifier,read,ok,strict,short _ (by decide : [121,105,101,108,100].length ≤ 10),
    short _ (by decide : [97,119,97,105,116].length ≤ 10)]

/-- For each unrepresentable length, a legal IdentifierReference with
that decoded length. Reserved-word spelling and local lowering succeed,
but the early StringValue comparison has no String to compare. -/
theorem overflow (c : Config) (r : Realm) (n : Nat) (large : 2^53 ≤ n) :
    ∃ (t : Token) (d : Parse c .IdentifierReference [] [t]),
      validIdentifier c.strict c.moduleGoal (root d) = true ∧
      (t.text.flatMap UTF16.encode).length = n ∧
      ExpressionErrors.checkPrimary c.strict c.moduleGoal false (root d) = .error .stringLimit ∧
      Syntax.translate r c false (root d) =
        .ok (.expression (Syntax.identifierExpr c.strict (t.text.flatMap UTF16.encode))) ∧
      ∀ δ h h' out, ¬ Runs δ h ((Syntax.identifierExpr c.strict
        (t.text.flatMap UTF16.encode)).eval r) h' out := by
  obtain ⟨t,p,size,decoded,complete⟩ := LiteralObjects.IdentifierParse.lexical c (n-1)
  have len : (t.text.flatMap UTF16.encode).length = n := by omega
  have wide : 10 < t.text.length := by
    have width := LiteralBounds.width_bounds t.text
    rw [← LiteralBounds.width_eq] at width
    omega
  refine ⟨t,parse p wide,?_⟩
  rw [root_name]
  obtain ⟨valid,read⟩ := long_valid c decoded wide
  have ready : runtimeCoversReady (named t [root p]) = true := by
    rw [runtimeCoversReady_eq]
    change (true && ((true && ((true && (fullyRefined (root p) && true)) && true)) && true)) = true
    rw [complete]
    rfl
  have missing : identifierStringValue (named t [root p]) = none := by
    unfold identifierStringValue
    rw [read]
    change fromUnits (t.text.flatMap UTF16.encode) = none
    unfold fromUnits
    rw [dite_eq_right (by omega)]
  refine ⟨valid,len,?_,translation r false rfl ready valid read,
    fun _ _ _ _ => unavailable c.strict (by omega)⟩
  change (if validIdentifier c.strict c.moduleGoal (named t [root p]) then
      if (identifierStringValue (named t [root p])).isSome then .ok () else .error .stringLimit
    else .error .syntaxError : ModuleResult Unit) = _
  rw [valid,missing]
  rfl

end Ecma262.Runtime.IdentifierReference
