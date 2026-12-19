module

public import Ecma262.Runtime.MethodDefinitionAudit.Execution
public import Ecma262.Runtime.GeneratorDefinitionAudit.Prototype
public import Ecma262.Runtime.ClassAudit.Construction

@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ReferenceRecords
open ObjectLiteralAudit (create setup)
open ClassAudit (current run_current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {k : Kind} {core : Node} {p : Parts} {cfg : Config}
    {path : List Nat} {ctx : ExecutionContext} {env : EnvId} {ps : List Parameter}

def Kind.proto (r : Realm) : Kind → ObjectId
  | .asynchronous => r.asyncFunctionProto
  | .generator => r.generatorFunctionProto false
  | .asyncGenerator => r.generatorFunctionProto true
  | _ => r.functionProto

def Parts.slots (p : Parts) (k : Kind) (core : Node) (cfg : Config) (path : List Nat)
    (ctx active : ExecutionContext) (env : EnvId) (stack : ContextStack) : FunctionSlots :=
  { sourceFlags := .ofConfig (p.inner cfg k)
    sourceText := sourceText core.span
    params := p.params k, code := p.code k, strict := (p.inner cfg k).strict
    thisMode := if (p.inner cfg k).strict then .strict else .global
    asynchronous := k.asyncMode, scope := env, privateEnv := ctx.privateEnv
    origin := getActiveScriptOrModule stack, site := ⟨active.templateRoot,path⟩ }

def closure (δ : Dispatch) (k : Kind) (p : Parts) (core : Node) (cfg : Config) (path : List Nat)
    (ctx : ExecutionContext) (env : EnvId) (length : Nat) : Effect ObjectId :=
  followed current fun active =>
  followed (run δ (Program.issue .contexts)) fun stack =>
  let slots := p.slots k core cfg path ctx active env stack
  followed (allocate {
    base := Ordinary.create (some (k.proto ctx.realm)),realm := some active.realm,
    callable := true,flavor := .function slots}) fun fn =>
  followed (run δ (setFunctionLength fn (Number.ofInt length))) fun _ =>
  success fn

theorem Layout.creation (shape : Layout k core p) :
    create k.family (p.tree cfg k core path) ctx env =
      ordinaryFunctionCreate (k.proto ctx.realm) (sourceText core.span) (p.params k) (p.code k)
        (p.inner cfg k).strict false env ctx.privateEnv k.asyncMode (some path)
        (.ofConfig (p.inner cfg k)) := by
  cases shape <;> rfl

/-- Both installation paths share these exact closure slots, intrinsic
prototype, source, captured environments, nonlexical this and length. -/
theorem Layout.run_create (shape : Layout k core p)
    (facts : ParameterAudit.Metadata k.parameterTag p.formal ps) :
    run δ (create k.family (p.tree cfg k core path) ctx env) =
      closure δ k p core cfg path ctx env (ParameterAudit.count ps) := by
  have length : expectedArgumentCount (p.params k) = ParameterAudit.count ps := facts.length
  rw [shape.creation]
  simp only [ordinaryFunctionCreate,closure,Bind.bind,pure,run_bind,run_current,run_done,run_alloc,
    followed_success,length]
  rfl

theorem Layout.getter_length (shape : Layout .getter core p) :
    expectedArgumentCount (p.params .getter) = 0 := by cases shape; rfl

theorem setter_length (syntaxForm : ParameterAudit.Layout .PropertySetParameterList frame) :
    ∃ arg, frame.children = [arg] ∧
      expectedArgumentCount (frame.node .PropertySetParameterList) =
        if formalHasInitializer arg then 0 else 1 := by
  cases syntaxForm with
  | @setter e ts ρ item =>
    refine ⟨e.node .FormalParameter,rfl,?_⟩
    change (List.takeWhile (fun n : Node => n.symbol == some .FormalParameter &&
      !formalHasInitializer n) [e.node .FormalParameter]).length = _
    simp only [List.takeWhile_cons]
    cases formalHasInitializer (e.node .FormalParameter) <;> rfl

theorem Layout.prototype (shape : Layout k core p) (gen : k.standard = none)
    (live : h.objects fn = some cell) (function : cell.flavor = .function slots)
    (ext : cell.base.extensible = true) (free : cell.base.own (key "prototype") = none) :
    Runs (ecmaDispatch initial opts host policy) h
      (setup k.family (p.tree cfg k core path) ctx fn) final out ↔
      ∃ proto, h.objects proto = none ∧
        final = GeneratorDefinitionAudit.attach h fn cell ctx.realm k.asyncMode proto ∧ out = .ok () := by
  cases shape <;> first | contradiction |
    exact GeneratorDefinitionAudit.prototype_iff live function ext free _ _

theorem constructor_choice (r : Realm) (name : Key ⊕ PrivateName) (proto parent : ObjectId)
    (source : Node) (tree : OrdinaryFunctionSyntax) (keyName : MethodName) :
    ClassAudit.choose δ r name proto parent (some ⟨source,.method tree keyName .ordinary⟩) =
      followed (constructorMethod δ tree keyName proto parent) fun info =>
      followed (run δ (makeClassConstructor info.closure)) fun _ =>
      followed (run δ (setFunctionName info.closure name)) fun _ =>
      success info.closure := by
  rw [← run_constructor]
  rfl

end Ecma262.Runtime.MethodDefinitionAudit
