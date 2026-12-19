module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar GeneratorDefinition ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {k : Kind} {p : Parts} {n : Node} {strict : Bool}

/-- Restrictions on references for a standalone generator. Contains
respects nested function boundaries and the separate rules for arrows. -/
def References (k : Kind) (p : Parts) : Prop :=
  containsNonterminal p.params .YieldExpression = false ∧
  (k.asynchronous = true → containsNonterminal p.params .AwaitExpression = false) ∧
  containsNonterminal p.params .SuperCall = false ∧
  containsNonterminal p.body .SuperCall = false ∧
  containsNonterminal p.params .SuperProperty = false ∧
  containsNonterminal p.body .SuperProperty = false

theorem references (k : Kind) (p : Parts) :
    (p.generator k).validReferences = true ↔ References k p := by
  rw [validReferences,standalone]
  simp only [References,GeneratorDefinition.hasDirectSuper,Parts.generator]
  cases k.asynchronous <;> simp [and_assoc]

def PermittedName (p : Parts) (strict : Bool) : Prop :=
  ∀ tree, p.binding = some tree → strict = true →
    ∃ id, boundNames tree = .ok [id] ∧ id.val ≠ [101,118,97,108] ∧
      id.val ≠ [97,114,103,117,109,101,110,116,115]

def Parameters (p : Parts) (strict : Bool) : Prop :=
  ∃ names locals, boundNames p.params = .ok names ∧ lexicallyDeclaredNames p.body = .ok locals ∧
    (requiresUniqueParameters strict p.params = true → names.Nodup) ∧
    ∀ x ∈ names, x ∉ locals

def Body (p : Parts) : Prop :=
  ∃ locals vars, lexicallyDeclaredNames p.body = .ok locals ∧ varDeclaredNames p.body = .ok vars ∧
    locals.Nodup ∧ (∀ x ∈ locals, x ∉ vars) ∧ validLabels p.body = true

private def lastChecks (k : Kind) (p : Parts) (strict : Bool) : ModuleResult Bool := do
  let names ← boundNames p.params
  if requiresUniqueParameters strict p.params then
    unless decide names.Nodup do return false
  let lexical ← lexicallyDeclaredNames p.body
  if names.any lexical.contains then return false
  return (p.generator k).validReferences

private theorem guard_iff {c : Bool} {e : ModuleResult Bool} :
    (if c then (.ok false : ModuleResult Bool) else e) = .ok true ↔ c = false ∧ e = .ok true := by
  cases c <;> simp

private theorem lastChecks_iff (k : Kind) (p : Parts) (strict : Bool) :
    lastChecks k p strict = .ok true ↔ Parameters p strict ∧ References k p := by
  unfold lastChecks Parameters
  cases ps : boundNames p.params with
  | error => simp [Bind.bind,Except.bind]
  | ok names =>
    cases lexicallyDeclaredNames p.body <;> cases requiresUniqueParameters strict p.params <;>
      by_cases uniq : names.Nodup <;>
      simp [Bind.bind,Except.bind,uniq,guard_iff,pure,Except.pure,references,List.any_eq_false]

private theorem permitted (k : Kind) (p : Parts) (outer : Bool)
    (simpleList : (hasUseStrictDirective p.body && !simple p.params) = false) :
    (p.generator k).valid outer = .ok true ↔
      PermittedName p (outer || hasUseStrictDirective p.body) ∧
      lastChecks k p (outer || hasUseStrictDirective p.body) = .ok true := by
  unfold valid
  rw [binding]
  dsimp only
  generalize eq : (outer || hasUseStrictDirective p.body) = strict'
  change (hasUseStrictDirective (p.generator k).body && !simple (p.generator k).params) = false at simpleList
  change (outer || hasUseStrictDirective (p.generator k).body) = strict' at eq
  simp only [simpleList,eq,Bool.false_eq_true,ite_false]
  cases strict' with
  | false => exact (and_iff_right (by simp [PermittedName] : PermittedName p false)).symm
  | true =>
    cases hb : p.binding with
    | none => exact (and_iff_right (by simp [PermittedName,hb] : PermittedName p true)).symm
    | some tree =>
      simp only [PermittedName,hb,Option.some.injEq,forall_eq']
      cases bn : boundNames tree with
      | error => simp [Bind.bind,Except.bind]
      | ok names =>
        rcases names with _|⟨id,_|rest⟩
        · simp [Bind.bind,Except.bind,ModuleNames.invalid]
        · by_cases ev : id.val = [101,118,97,108] <;>
            by_cases ar : id.val = [97,114,103,117,109,101,110,116,115] <;>
              simp [Bind.bind,Except.bind,pure,Except.pure,ev,ar,lastChecks,Parts.generator]
        · simp [Bind.bind,Except.bind,ModuleNames.invalid]

private theorem guard'_iff {c : Bool} {e : ModuleResult Bool} :
    (if c then e else .ok false) = .ok true ↔ c = true ∧ e = .ok true := by
  cases c <;> simp

private theorem labels_iff {c big : Bool} :
    (if c then (.ok true : ModuleResult Bool) else
      if big then do throw .stringLimit; return false else .ok false) = .ok true ↔ c = true := by
  cases c <;> cases big <;> constructor <;> intro h <;> first | rfl | contradiction | cases h

theorem body_iff (k : Kind) (p : Parts) :
    (p.generator k).validBody = .ok true ↔ Body p := by
  unfold validBody Body
  simp only [Parts.generator]
  cases lexicallyDeclaredNames p.body with
  | error => simp [Bind.bind,Except.bind]
  | ok locals =>
    cases varDeclaredNames p.body <;>
      simp only [Bind.bind,Except.bind,pure,Except.pure,guard'_iff] <;>
      simp [and_assoc]
    intro _ _
    exact labels_iff (big := StatementErrors.oversizedLabel p.body)

def Accepts (k : Kind) (p : Parts) (outer : Bool) : Prop :=
  (hasUseStrictDirective p.body = true → simple p.params = true) ∧
  PermittedName p (outer || hasUseStrictDirective p.body) ∧
  Parameters p (outer || hasUseStrictDirective p.body) ∧ References k p ∧ Body p

theorem both (g : GeneratorDefinition) (outer : Bool) :
    (do
      unless ← g.valid outer do return false
      g.validBody : ModuleResult Bool) = .ok true ↔
      g.valid outer = .ok true ∧ g.validBody = .ok true := by
  cases g.valid outer with
  | error => simp [Bind.bind,Except.bind]
  | ok v => cases v <;> simp [Bind.bind,Except.bind,pure,Except.pure]

/-- All generator checks evaluated by the generator-specific validator,
including its function-body scope. Other grammar nodes have independent
early errors. The forward direction needs no totality hypotheses about
the operations on names. -/
theorem Layout.accepts (layout : Layout k n p) (outer : Bool) :
    validGenerator outer n = .ok true ↔ Accepts k p outer := by
  unfold validGenerator
  rw [layout.extract]
  change (do
    unless ← (p.generator k).valid outer do return false
    (p.generator k).validBody : ModuleResult Bool) = .ok true ↔ _
  rw [both,body_iff]
  cases e : (hasUseStrictDirective p.body && !simple p.params) with
  | false =>
    rw [permitted k p outer e,lastChecks_iff]
    have allows : hasUseStrictDirective p.body = true → simple p.params = true := by
      simpa using e
    simp only [Accepts,and_assoc]
    exact (and_iff_right allows).symm
  | true =>
    have issue : (p.generator k).valid outer = .ok false := by
      change (hasUseStrictDirective (p.generator k).body && !simple (p.generator k).params) = true at e
      simp only [valid,e,ite_true]; rfl
    simp at e
    simp [Accepts,issue,e]

def Compilable (cfg : Config) (k : Kind) (p : Parts) (program : ScriptBody) : Prop :=
  Accepts k p cfg.strict ∧ validLabelsFor (p.inner cfg) p.body = true ∧
  program.freeBreak = false ∧ program.freeContinue = false ∧ program.namesValid = true ∧
  ∀ name, p.binding = some name →
    validIdentifier (p.inner cfg).strict cfg.moduleGoal name = true ∧ p.name.isSome = true

theorem Layout.compilable (layout : Layout k n p) (cfg : Config) (program : ScriptBody) :
    check cfg n p program = .ok () ↔ Compilable cfg k p program := by
  unfold check Compilable
  rw [← layout.accepts]
  cases validGenerator cfg.strict n with
  | error err => cases err <;> simp [Validation,Bind.bind,Except.bind]
  | ok b =>
    cases b with
    | false => simp [Validation,Bind.bind,Except.bind]
    | true =>
      simp only [Validation,Bind.bind,Except.bind,permits,true_and]
      by_cases good : validLabelsFor (p.inner cfg) p.body = true
      · simp only [good,ite_true,true_and]
        by_cases escapes : (program.freeBreak || program.freeContinue || !program.namesValid) = true
        · simp only [escapes,ite_true]
          simp at escapes
          rcases escapes with (h|h)|h <;> simp [h] <;> intro h <;> cases h
        · rw [ite_eq_right escapes]
          simp at escapes
          simp only [escapes,true_and]
          cases e : p.binding with
          | none => simp [pure,Except.pure]
          | some name =>
            simp only [Option.some.injEq,forall_eq']
            cases validIdentifier (p.inner cfg).strict cfg.moduleGoal name <;>
              cases p.name <;> simp [pure,Except.pure] <;> intro h <;> cases h
      · simp only [good,Bool.false_eq_true,ite_false,false_and,iff_false]
        intro h; cases h

end Ecma262.Runtime.GeneratorDefinitionAudit
