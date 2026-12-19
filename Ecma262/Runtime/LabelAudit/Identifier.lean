module

public import Ecma262.Runtime.LoopAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem valid_weaken (node : Node) (cfg : Config)
    (ok : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node = true) :
    validIdentifier cfg.strict cfg.moduleGoal node = true := by
  generalize cfg.strict = a, cfg.moduleGoal = b at *
  cases a <;> cases b <;> try assumption
  cases node <;> try contradiction
  unfold validIdentifier at *
  simp only [Bool.or_true,Bool.true_or,Bool.false_or,Bool.false_and] at *
  split at ok <;> simp_all
  iterate 4 (split at ok <;> try contradiction)
  simp_all

/-- A label never uses IdentifierReference or BindingIdentifier
evaluation. Validation uses the grammatical context of the identifier.
StringValue is computed on the same child, including any escapes. -/
theorem identifier (node : Node) (tag : node.symbol = some .LabelIdentifier)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool) :
    compile r opts node path cfg tail =
      if validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node then
        match identifierStringValue node with
        | some s => .ok (.name s)
        | none => .error .stringLimit
      else .error .syntaxError := by
  cases node with
  | terminal => contradiction
  | token nt t xs => cases tag; rfl
  | production nt ts ρ xs =>
    cases tag
    let n := Node.production .LabelIdentifier ts ρ xs
    have statement : accepted r opts cfg n =
        (if validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal n then .ok ()
          else .error .syntaxError) := by
      change (if validIdentifier (cfg.moduleGoal || cfg.strict) cfg.moduleGoal n then
        pure () else throw .syntaxError : ModuleResult Unit) = _
      rw [Bool.or_comm cfg.moduleGoal]
      split <;> rfl
    unfold accepted at statement
    change compile r opts n path cfg tail = _
    conv => lhs;unfold compile;rw [Node.fold];delta compileNode;rw [statement]
    cases valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal n with
    | false => rfl
    | true =>
      have again := valid_weaken n cfg valid
      change (do
        unless validIdentifier cfg.strict cfg.moduleGoal n do throw .syntaxError
        let some name := identifierStringValue n | throw .stringLimit
        return .name name : Syntax.Translation Piece) = _
      rw [again]
      cases identifierStringValue n <;> rfl

end Ecma262.Runtime.LabelAudit
