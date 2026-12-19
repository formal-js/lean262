module

public import Ecma262.Grammar.SourceCode

@[expose] public section

namespace Ecma262.Grammar.EvalEarlyAudit
open SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {tree : Node} {features : Features} {d : Option EvalContext}
  {ts us : Stream} {ρ σ : Env} {xs : List Node} {src : Source}

/-- The four context-dependent tests in PerformEval. In particular a
new.target occurrence requires a Function Environment Record, not an
actual constructor invocation, and super() requires a derived constructor. -/
def Allowed (ctx : EvalContext) (n : Node) : Prop :=
  (containsNonterminal n .NewTarget = true → ctx.inFunction = true) ∧
  (containsNonterminal n .SuperProperty = true → ctx.inMethod = true) ∧
  (containsNonterminal n .SuperCall = true → ctx.derivedConstructor = true) ∧
  (containsArguments n = true → ctx.classFieldInitializer = false)

theorem context (ctx : EvalContext) (tree : Node) :
    checkEvalContext ctx tree = .ok () ↔ Allowed ctx tree := by
  unfold checkEvalContext
  split
  · rename_i bad
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at bad
    exact iff_of_false (by intro h; cases h) (by unfold Allowed; grind)
  · rename_i good
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at good
    exact iff_of_true rfl (by unfold Allowed; grind)

/-- Indirect eval must additionally pass the Script early errors. A direct
eval defers private name validation to EvalDeclarationInstantiation. -/
def Permitted (d : Option EvalContext) (n : Node) : Prop :=
  Allowed (d.getD {}) n ∧ (d = none →
    containsSymbol n (.terminal "super") = false ∧ allPrivateIdentifiersValid n [] = true)

abbrev body (us : Stream) (σ : Env) (xs : List Node) := Node.production .ScriptBody us σ xs
abbrev script (ts : Stream) (ρ : Env) (us : Stream) (σ : Env) (xs : List Node) :=
  Node.production .Script ts ρ [body us σ xs]

theorem top (d : Option EvalContext) :
    checkTopLevel (.eval d) (script ts ρ us σ xs) = .ok () ↔
      checkScope (body us σ xs) = .ok () ∧ Permitted d (body us σ xs) := by
  unfold Permitted
  rw [← context]
  unfold script body
  simp only [checkTopLevel, Bind.bind, Except.bind]
  cases scope : checkScope (.production .ScriptBody us σ xs) with
  | error => simp
  | ok =>
    cases check : checkEvalContext (d.getD {}) (.production .ScriptBody us σ xs) with
    | error => simp
    | ok =>
      cases d with
      | some => simp; rfl
      | none =>
        have good := (context _ _).mp check
        have noNew : containsNonterminal (.production .ScriptBody us σ xs) .NewTarget = false :=
          Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (good.1 h))
        simp [noNew]
        split <;> simp_all
        · grind
        · rfl

/-- Source-code checks independent of the four eval context tests and
the Script-specific exclusions. Keep non-syntax failures explicit. -/
def Prior (d : Option EvalContext) (features : Features) (tree inner : Node) : Prop :=
  checkTreeMode { (Entry.eval d).config features with
    strict := (Entry.eval d).origin.initial tree } features tree false = .ok () ∧
  checkScope inner = .ok ()

theorem accepted :
    let tree := script ts ρ us σ xs
    let mode := { (Entry.eval d).config features with strict := (Entry.eval d).origin.initial tree }
    Accepted (.eval d) features src tree ↔
      ASI.RefinedText ((Entry.eval d).config features) .Script [] src tree ∧
      ValidExpressions mode features.callTargets false tree ∧
      Prior d features tree (body us σ xs) ∧ Permitted d (body us σ xs) := by
  intro tree mode
  have checks : check (.eval d) features tree = .ok () ↔
      Prior d features tree (body us σ xs) ∧ Permitted d (body us σ xs) := by
    change (do checkTreeMode mode features tree false
               checkTopLevel (.eval d) tree : ModuleResult Unit) = .ok () ↔ _
    unfold Prior
    cases first : checkTreeMode mode features tree false with
    | error => simp [Bind.bind,Except.bind]
    | ok =>
      change checkTopLevel (.eval d) tree = .ok () ↔ _
      rw [top]
      exact ⟨fun ⟨s,g⟩ => ⟨⟨rfl,s⟩,g⟩,fun ⟨⟨_,s⟩,g⟩ => ⟨s,g⟩⟩
  exact ⟨fun h => ⟨h.parsed,h.patterns,checks.mp h.errors⟩,
    fun ⟨p,v,h⟩ => ⟨p,checks.mpr h,v⟩⟩

theorem reject (prior : Prior d features (script ts ρ us σ xs) (body us σ xs))
    (bad : ¬ Permitted d (body us σ xs)) :
    check (.eval d) features (script ts ρ us σ xs) = .error .syntaxError := by
  have invalid := mt (top (ts := ts) (ρ := ρ) (us := us) (σ := σ) (xs := xs) d).mp
    (fun h => bad h.2)
  simp only [check,checkMode,Bind.bind,Except.bind,prior.1]
  unfold checkTopLevel at invalid ⊢
  try unfold script body at invalid
  try unfold script body at ⊢
  unfold body at prior
  simp only [Bind.bind,Except.bind,prior.2,checkEvalContext] at invalid ⊢
  split
  · rename_i err heq
    split at heq
    · cases heq; rfl
    · cases heq
  · rename_i val heq
    rw [heq] at invalid
    split
    · rename_i yes
      exact False.elim (invalid (by simp [yes]; rfl))
    · rename_i no
      split
      · rfl
      · rename_i good
        exact False.elim (invalid (by simp [no,good]; rfl))

end Ecma262.Grammar.EvalEarlyAudit
