module

public import Ecma262.Runtime.StatementAudit.LabelledGrammar

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open LabelAudit
variable {kind : LabelAudit.Kind} {tree idNode body : Node}
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open AnnexC StrictMode

structure Visit (n : Node) (path : List Nat) (x : Node) : Prop where
  found : occurrence n path.reverse = some x
  inherited : Inherit n path x

theorem Visit.down (parent : Visit n path (.production nt ts ρ xs))
    (kind : nt = .LabelledStatement ∨ nt = .LabelledItem) (seen : xs[i]? = some x) :
    Visit n (i::path) x := by
  refine ⟨by rw [List.reverse_cons];exact occurrence_child parent.found seen,?_⟩
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,parent.inherited]
  simp only [List.singleton_append,atPath,Node.children,seen]
  rcases kind with rfl|rfl <;> cases outer <;> cases x <;> rfl

theorem Visit.checked (p : Visit n path x) (ok : Accepted .script (sourceFeatures r opts) src n)
    (tag : x.symbol = some .LabelIdentifier ∨ x.symbol = some .LabelledItem) :
    validStatementNode (effective r (config r (base r) n))
      (sourceFeatures r opts).callTargets (sourceFeatures r opts).catchVariables x = .ok () := by
  have query : atPath (scriptIsStrict n) n path.reverse = some (scriptIsStrict n) := by
    have eq := p.inherited (scriptIsStrict n) []
    rw [List.append_nil] at eq
    rw [eq,atPath,mode]
    rcases tag with a|a <;> rw [a] <;> cases scriptIsStrict n <;> rfl
  unfold effective config base
  simp only [Bool.or_self]
  exact (local_checked ok p.found query).1

theorem label_value (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Visit n path (.production .LabelIdentifier ts ρ xs)) :
    ∃ name, identifierStringValue (.production .LabelIdentifier ts ρ xs) = some name ∧
      LabelAudit.decode (config r (base r) n) (.production .LabelIdentifier ts ρ xs) = .ok name := by
  obtain ⟨name,value⟩ := label_name ok p.found rfl
  have valid := p.checked ok (.inl rfl)
  let cfg := config r (base r) n
  have test : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal (.production .LabelIdentifier ts ρ xs) = true := by
    change (do
      unless validIdentifier (cfg.moduleGoal || cfg.strict) cfg.moduleGoal (.production .LabelIdentifier ts ρ xs) do throw .syntaxError : ModuleResult Unit) =
      .ok () at valid
    rw [Bool.or_comm cfg.moduleGoal] at valid
    split at valid <;> first | assumption | contradiction
  refine ⟨name,value,?_⟩
  unfold LabelAudit.decode
  rw [ite_eq_left test,value]

theorem item_allowed (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Visit n path (.production .LabelledItem ts ρ [.production kind.goal us σ xs])) :
    kind.allowed (effective r (config r (base r) n)) = true := by
  have valid := p.checked ok (.inr rfl)
  generalize effective r (config r (base r) n) = cfg at valid ⊢
  cases kind
  · rfl
  · cases h : cfg.annexB <;> cases t : (cfg.strict || cfg.moduleGoal) <;>
      simp [validStatementNode,Node.symbol,StatementErrors.direct,Node.children,
        LabelAudit.Kind.goal,LabelAudit.Kind.allowed,h,t,Bool.or_comm cfg.moduleGoal] at valid ⊢ <;>
        contradiction

theorem atLabel (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Visit n path tree) (layout : LabelAudit.Layout kind tree idNode body) :
    (∃ name, identifierStringValue idNode = some name ∧
      LabelAudit.decode (config r (base r) n) idNode = .ok name) ∧
      kind.allowed (effective r (config r (base r) n)) = true ∧ Visit n (0::2::path) body := by
  cases layout
  have item := p.down (i := 2) (.inl rfl) rfl
  exact ⟨label_value ok (p.down (i := 0) (.inl rfl) rfl),item_allowed ok item,
    item.down (.inr rfl) rfl⟩

end Ecma262.Runtime.StatementAudit.Labelled
