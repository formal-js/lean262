module

public import Ecma262.Runtime.MethodDefinitionAudit.Refinement
public import Ecma262.Runtime.ParameterAudit.Static
public import Ecma262.Runtime.GeneratorDefinitionAudit.Checks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar
open ParameterAudit (Frame)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {cfg : Config} {node core : Node} {k : Kind} {p : Parts} {ps : List Parameter}

theorem Definition.layout (d : Definition k node core p) : Layout k core p := by
  cases d <;> assumption

theorem Definition.properties (d : Definition k node core p) :
    Classes.definition node = core ∧ Classes.elementName node = some p.key ∧
    specialMethod node = decide (k ≠ .ordinary) := by
  cases d <;> rename_i nesting shape <;> cases shape <;>
    first | contradiction | exact ⟨rfl,rfl,rfl⟩

def Parts.directSuper (p : Parts) (k : Kind) : Bool :=
  containsNonterminal (p.params k) .SuperCall || containsNonterminal (p.code k) .SuperCall

theorem Layout.super (shape : Layout k core p) : classHasDirectSuper core = p.directSuper k := by
  have trailing (x y : Bool) : (x || (y || false)) = (x || y) := by simp
  cases shape <;> try apply trailing
  exact Bool.or_false _

theorem Definition.super (d : Definition k node core p) :
    classHasDirectSuper node = p.directSuper k := by
  rw [← d.layout.super]
  cases d <;> rename_i nesting shape <;> cases shape <;> rfl

def Parts.generator (p : Parts) (k : Kind) : GeneratorDefinition :=
  ⟨.method p.key,k.asyncMode,p.params k,p.code k⟩

theorem Layout.extract (shape : Layout k core p) (gen : k.standard = none) :
    GeneratorDefinition.ofNode core = .ok (p.generator k) := by
  cases shape <;> first | contradiction | rfl

theorem Definition.check (cfg : Config) (d : Definition k node core p) :
    SourceCode.checkFunction cfg node =
      if k.nested then .ok () else SourceCode.checkFunction cfg core := by
  cases d <;> rename_i nesting shape <;> rw [nesting] <;> rfl

def methodChecks (cfg : Config) (k : Kind) (p : Parts) : ModuleResult Unit := do
  SourceCode.checkParameters cfg.strict true (p.params k) (p.code k)
  if k == .asynchronous && containsNonterminal (p.params k) .AwaitExpression then throw .syntaxError
  if k == .asynchronous && p.directSuper k then throw .syntaxError

def checks (cfg : Config) (core : Node) (k : Kind) (p : Parts) : ModuleResult Unit :=
  match k with
  | .getter => .ok ()
  | .generator | .asyncGenerator => do
    unless ← validGenerator cfg.strict core do throw .syntaxError
  | _ => methodChecks cfg k p

theorem Layout.check (cfg : Config) (shape : Layout k core p) :
    SourceCode.checkFunction cfg core = checks cfg core k p := by
  have guard := shape.super
  cases shape <;> try rfl
  · rename_i w ts ρ a b c d key body kw
    have token : Supplemental.terminal (.terminal w) [103,101,116] = true := by
      change (spelling w == [103,101,116]) = true
      simp [kw]
    change (if Supplemental.terminal (.terminal w) [103,101,116] then .ok () else
      ModuleNames.invalid (.production .MethodDefinition ts ρ [.terminal w,key.node .ClassElementName,
        .terminal a,.terminal b,.terminal c,body.node .FunctionBody,.terminal d])) = (.ok () : ModuleResult Unit)
    rw [token]; rfl
  · unfold checks methodChecks
    simp only [← guard]
    rfl

/-- All methods that actually have a parameter production require unique
BoundNames. This includes names inside the setter's one binding pattern. -/
def Allowed (k : Kind) (p : Parts) (ps : List Parameter) (locals : List JSString) : Prop :=
  (hasUseStrictDirective (p.code k) = true → simpleParameters ps = true) ∧
  (parameterNames ps).Nodup ∧ (∀ x ∈ parameterNames ps, x ∉ locals) ∧
  (k.asyncMode = true → containsNonterminal (p.params k) .AwaitExpression = false) ∧
  (k.nested = true → p.directSuper k = false) ∧
  (k.standard = none → containsNonterminal (p.params k) .YieldExpression = false)

private theorem when_iff {c : Bool} {e : ModuleResult Unit} :
    (if c then (.error .syntaxError : ModuleResult Unit) else e) = .ok () ↔
      c = false ∧ e = .ok () := by cases c <;> simp

private theorem parameter_iff (cfg : Config)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps)
    (locals : lexicallyDeclaredNames (p.code k) = .ok names) :
    SourceCode.checkParameters cfg.strict true (p.params k) (p.code k) = .ok () ↔
    (hasUseStrictDirective (p.code k) = true → simpleParameters ps = true) ∧
    (parameterNames ps).Nodup ∧ (∀ x ∈ parameterNames ps, x ∉ names) := by
  unfold Parts.params
  rw [facts.definition cfg.strict true locals]
  rw [when_iff,when_iff,when_iff]
  simp [List.any_eq_false]

private theorem remaining {x : ModuleResult Unit} {a b : Bool} :
    (do
      x
      if a then throw .syntaxError
      if b then throw .syntaxError : ModuleResult Unit) = .ok () ↔
    x = .ok () ∧ a = false ∧ b = false := by
  rcases x with e|⟨⟩ <;> cases a <;> cases b <;> simp <;> first | rfl | intro eq; cases eq

theorem standard_iff (cfg : Config) (ordinary : k.standard ≠ none) (hasParams : k ≠ .getter)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps)
    (locals : lexicallyDeclaredNames (p.code k) = .ok names) :
    methodChecks cfg k p = .ok () ↔ Allowed k p ps names := by
  unfold methodChecks
  rw [remaining,parameter_iff cfg facts locals]
  cases k <;> first | contradiction | simp [Allowed,Kind.asyncMode,Kind.nested,Kind.standard,and_assoc]

def Body (k : Kind) (p : Parts) : Prop :=
  GeneratorDefinitionAudit.Body ⟨none,p.params k,p.code k⟩

private theorem validBody_iff (k : Kind) (p : Parts) :
    (p.generator k).validBody = .ok true ↔ Body k p :=
  GeneratorDefinitionAudit.body_iff ⟨k.asyncMode,false⟩ ⟨none,p.params k,p.code k⟩

private theorem generatorChecks (strict : Bool) (kind : k.standard = none)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps)
    (locals : lexicallyDeclaredNames (p.code k) = .ok names) :
    (p.generator k).valid strict = .ok true ↔ Allowed k p ps names := by
  have simple : GeneratorDefinition.simple (p.params k) = simpleParameters ps := by
    cases k <;> first | contradiction | exact facts.simple
  have unique (s : Bool) : GeneratorDefinition.requiresUniqueParameters s (p.params k) = true := by
    cases k <;> cases s <;> first | contradiction | rfl
  have bound : boundNames (p.params k) = .ok (parameterNames ps) := facts.bound
  have refs : (p.generator k).validReferences = true ↔
      (k.asyncMode = true → containsNonterminal (p.params k) .AwaitExpression = false) ∧
      (k.nested = true → p.directSuper k = false) ∧
      (k.standard = none → containsNonterminal (p.params k) .YieldExpression = false) := by
    cases k <;> first | contradiction | skip
    all_goals
      simp [GeneratorDefinition.validReferences,GeneratorDefinition.isMethod,
        GeneratorDefinition.hasDirectSuper,Parts.generator,Parts.directSuper,
        Kind.asyncMode,Kind.nested,Kind.standard,and_assoc,and_comm,and_left_comm]
  change _ ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [← refs]
  have binding : (p.generator k).binding = none := rfl
  unfold GeneratorDefinition.valid
  change (do
    let directive := hasUseStrictDirective (p.code k)
    let inner := strict || directive
    if directive && !GeneratorDefinition.simple (p.params k) then return false
    if inner then
      if let some name := (p.generator k).binding then
        let [id] ← boundNames name | ModuleNames.invalid name
        if id.val == [101,118,97,108] || id.val == [97,114,103,117,109,101,110,116,115] then
          return false
    let xs ← boundNames (p.params k)
    if GeneratorDefinition.requiresUniqueParameters inner (p.params k) then
      unless decide xs.Nodup do return false
    let ys ← lexicallyDeclaredNames (p.code k)
    if xs.any ys.contains then return false
    return (p.generator k).validReferences : ModuleResult Bool) = _ ↔ _
  rw [simple,bound,locals,binding]
  have guardEq (c v : Bool) : (if c then (.ok false : ModuleResult Bool) else .ok v) = .ok true ↔
      c = false ∧ v = true := by cases c <;> simp
  cases strict <;> cases hasUseStrictDirective (p.code k) <;>
    cases simpleParameters ps <;> by_cases nodup : (parameterNames ps).Nodup <;>
    simp [Bind.bind,Except.bind,pure,Except.pure,unique,nodup,guardEq,List.any_eq_false]

private theorem both (x y : ModuleResult Bool) :
    (do
      unless ← x do return false
      y : ModuleResult Bool) = .ok true ↔ x = .ok true ∧ y = .ok true := by
  rcases x with e|(_|_) <;> simp [Bind.bind,Except.bind,pure,Except.pure]

theorem Layout.generator_iff (shape : Layout k core p) (strict : Bool) (gen : k.standard = none)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps)
    (locals : lexicallyDeclaredNames (p.code k) = .ok names) :
    validGenerator strict core = .ok true ↔ Allowed k p ps names ∧ Body k p := by
  unfold validGenerator
  rw [shape.extract gen]
  change (do
    unless ← (p.generator k).valid strict do return false
    (p.generator k).validBody : ModuleResult Bool) = .ok true ↔ _
  rw [both,generatorChecks strict gen facts locals,validBody_iff]

private theorem generatorSuccess (x : ModuleResult Bool) :
    (do unless ← x do throw .syntaxError : ModuleResult Unit) = .ok () ↔ x = .ok true := by
  rcases x with e|(_|_) <;> simp <;> first | rfl | intro h; cases h

/-- Complete success criterion for the definition's own function
check. Independent checks on nested definitions, class constructors
and object-literal super calls run at their corresponding nodes. -/
theorem Layout.accepts (cfg : Config) (shape : Layout k core p)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps)
    (locals : lexicallyDeclaredNames (p.code k) = .ok names) :
    SourceCode.checkFunction cfg core = .ok () ↔
      (k ≠ .getter → Allowed k p ps names) ∧ (k.standard = none → Body k p) := by
  rw [shape.check]
  cases k
  · exact (standard_iff cfg (by decide) (by decide) facts locals).trans (by simp [Kind.standard])
  · simp [checks,Kind.standard]
  · exact (standard_iff cfg (by decide) (by decide) facts locals).trans (by simp [Kind.standard])
  · exact (standard_iff cfg (by decide) (by decide) facts locals).trans (by simp [Kind.standard])
  all_goals
    simp only [checks,generatorSuccess,shape.generator_iff cfg.strict rfl facts locals]
    simp [Kind.standard]

end Ecma262.Runtime.MethodDefinitionAudit
