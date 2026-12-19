module

public import Ecma262.Runtime.MethodDefinitionAudit.Static
public import Ecma262.Runtime.ClassAudit.Build
public import Ecma262.Runtime.ObjectLiteralAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ScriptSyntax
open ParameterAudit (Frame)
open LoopAudit (compile)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {cfg : Config} {node core : Node} {k : Kind} {p : Parts} {ps : List Parameter}
    {r : Realm} {opts : Options} {path : List Nat} {tail : Bool} {name : IR.MethodKey}
    {program : ScriptBody} {op : MethodKind}

def Parts.inner (p : Parts) (cfg : Config) (k : Kind) :=
  {cfg with strict := hasUseStrictDirective (p.code k) || cfg.strict}

/-- Strict code stays strict in a method. -/
theorem Parts.inner_of_strict (p : Parts) {cfg : Config} (k : Kind) (h : cfg.strict = true) :
    p.inner cfg k = cfg := by
  cases cfg
  simp only at h
  subst h
  simp [Parts.inner]

def Parts.tree (p : Parts) (cfg : Config) (k : Kind) (core : Node) (path : List Nat) :
    OrdinaryFunctionSyntax :=
  ⟨sourceText core.span,p.params k,p.code k,(p.inner cfg k).strict,k.asyncMode,path,
    .ofConfig (p.inner cfg k)⟩

def Kind.family (k : Kind) : ObjectLiteralAudit.Kind :=
  match k.standard with | some op => .standard op | none => .generator

def Kind.member (k : Kind) (tree : OrdinaryFunctionSyntax) (name : IR.MethodKey) : IR.Member :=
  match k.standard with
  | some op => .method tree name op
  | none => .generatorMethod tree name

def parameters (r : Realm) (opts : Options) (p : Parts) (k : Kind) : CompilePiece :=
  if k == .getter then fun _ _ _ => .ok (.params [])
  else compile r opts (p.params k)

structure Children (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (k : Kind) (p : Parts) (name : IR.MethodKey) (ps : List Parameter) (program : ScriptBody) : Prop where
  key : compile r opts p.key (2::path) cfg false = .ok (ClassAudit.keyPart name)
  params : parameters r opts p k (0::path) (p.inner cfg k) false = .ok (.params ps)
  body : compile r opts (p.code k) (1::path) (p.inner cfg k)
    (Tail.functionRoot (p.inner cfg k).strict (p.code k)) = .ok (.body program)

theorem parameter_success (h : ParameterAudit.Compiled r opts (p.inner cfg k) (0::path)
    k.parameterTag p.formal ps) (actual : k ≠ .getter) :
    parameters r opts p k (0::path) (p.inner cfg k) false = .ok (.params ps) ↔
      (parameterNames ps).Nodup := by
  rw [parameters,ite_eq_right (by simpa using actual)]
  change DeclarationAudit.compile _ _ _ _ _ = _ ↔ _
  rw [Parts.params,h.accepted]
  have demand : ParameterAudit.uniqueAt (p.inner cfg k).strict k.parameterTag p.formal = true := by
    cases k <;> first | contradiction | rfl
  simp [demand]

theorem getter_params (shape : Layout .getter core p) :
    p.params .getter = emptyMethodParams ∧
    parameters r opts p .getter (0::path) (p.inner cfg .getter) false = .ok (.params []) := by
  cases shape; exact ⟨rfl,rfl⟩

theorem Definition.delegate (d : Definition k node core p) :
    compile r opts node path cfg tail = compile r opts core path cfg false := by
  cases d with
  | direct _ shape => cases shape <;> rfl
  | wrapped _ shape =>
    conv => lhs; unfold compile; rw [Node.fold,Node.foldChildren,Node.foldChildren]
    cases shape <;> rfl

theorem Layout.standard (shape : Layout k core p) (standard : k.standard = some op) :
    compile r opts core path cfg tail = methodPiece path cfg core (p.params k) (p.code k) op
      (compile r opts p.key) (parameters r opts p k) (compile r opts (p.code k)) := by
  cases shape <;> cases standard <;> rfl

theorem Layout.generator_dispatch (shape : Layout k core p) (gen : k.standard = none) :
    compile r opts core path cfg tail = generatorPiece path cfg core
      (Node.foldChildren (compileNode r opts) core.children) := by
  cases shape <;> first | contradiction | rfl

theorem Layout.inputs (shape : Layout k core p) (gen : k.standard = none) (r : Realm) (opts : Options) :
    (((core.children.zip (Node.foldChildren (compileNode r opts) core.children)).filter
      (·.1.symbol.isSome)).map Prod.snd).reverse =
    [compile r opts (p.code k),parameters r opts p k,compile r opts p.key] := by
  cases shape <;> first | contradiction | rfl

theorem keyPart (name : IR.MethodKey) : methodKey (ClassAudit.keyPart name) = .ok name := by
  cases name <;> rfl

def blocked (k : Kind) (p : Parts) (ps : List Parameter) (program : ScriptBody) : Bool :=
  (hasUseStrictDirective (p.code k) && !simpleParameters ps) ||
    (k.asyncMode && containsNonterminal (p.params k) .AwaitExpression) ||
    (parameterNames ps).any (program.lexical.map LexicalName.name).contains ||
    program.freeBreak || program.freeContinue || !program.namesValid

def output (cfg : Config) (path : List Nat) (k : Kind) (core : Node)
    (p : Parts) (name : IR.MethodKey) (ps : List Parameter) (program : ScriptBody) :
    Syntax.Translation Piece := do
  if k.standard.isNone then
    if let .error err := GeneratorDefinitionAudit.Validation (validGenerator cfg.strict core) then throw err
  unless validLabelsFor (p.inner cfg k) (p.code k) do throw (labelError (p.code k))
  if k.standard.isNone then
    if program.freeBreak || program.freeContinue || !program.namesValid then throw .syntaxError
  else if blocked k p ps program then throw .syntaxError
  return .member (k.member (p.tree cfg k core path) name)

theorem Layout.compile_standard (shape : Layout k core p) (standard : k.standard = some op)
    (inputs : Children r opts cfg path k p name ps program) :
    compile r opts core path cfg tail = output cfg path k core p name ps program := by
  rw [shape.standard standard]
  have async : (op == .asynchronous) = k.asyncMode := by cases k <;> cases standard <;> rfl
  unfold methodPiece
  rw [inputs.key]
  change (do
    let property ← methodKey (ClassAudit.keyPart name)
    unless validLabelsFor (p.inner cfg k) (p.code k) do throw (labelError (p.code k))
    let .params parsed ← parameters r opts p k (0::path) (p.inner cfg k) false |
      throw (.unsupported (p.params k).symbol)
    let .body body ← compile r opts (p.code k) (1::path) (p.inner cfg k)
      (Tail.functionRoot (p.inner cfg k).strict (p.code k)) | throw (.unsupported (p.code k).symbol)
    if (hasUseStrictDirective (p.code k) && !simpleParameters parsed) ||
        ((op == .asynchronous) && containsNonterminal (p.params k) .AwaitExpression) ||
        (parameterNames parsed).any (body.lexical.map LexicalName.name).contains ||
        body.freeBreak || body.freeContinue || !body.namesValid then throw .syntaxError
    return .member (.method {p.tree cfg k core path with asynchronous := op == .asynchronous}
      property op) : Syntax.Translation Piece) = _
  rw [keyPart,inputs.params,inputs.body,async]
  unfold output Kind.member
  rw [standard]
  cases validLabelsFor (p.inner cfg k) (p.code k) <;> rfl

theorem Layout.compile_generator (shape : Layout k core p) (gen : k.standard = none)
    (inputs : Children r opts cfg path k p name ps program) :
    compile r opts core path cfg tail = output cfg path k core p name ps program := by
  rw [shape.generator_dispatch gen]
  have body := inputs.body
  have noTail : Tail.functionRoot (p.inner cfg k).strict (p.code k) = false := by
    cases k <;> first | contradiction | simp [Tail.functionRoot,Parts.code,Kind.bodyTag,
        Frame.node,Node.symbol]
  rw [noTail] at body
  unfold generatorPiece output Kind.member
  rw [gen]
  simp only [shape.extract gen,shape.inputs gen r opts]
  cases validGenerator cfg.strict core with
  | error e => cases e <;> rfl
  | ok b =>
    cases b
    · rfl
    change (do
      unless validLabelsFor (p.inner cfg k) (p.code k) do throw (labelError (p.code k))
      let .params _ ← parameters r opts p k (0::path) (p.inner cfg k) false |
        throw (.unsupported (p.params k).symbol)
      let .body body ← compile r opts (p.code k) (1::path) (p.inner cfg k) false |
        throw (.unsupported (p.code k).symbol)
      if body.freeBreak || body.freeContinue || !body.namesValid then throw .syntaxError
      return .member (.generatorMethod (p.tree cfg k core path)
        (← methodKey (← compile r opts p.key (2::path) cfg false))) : Syntax.Translation Piece) = _
    rw [inputs.params,body,inputs.key]
    cases validLabelsFor (p.inner cfg k) (p.code k) <;> cases name <;> rfl

/-- Wrapper nodes delegate without a new template site. The method's
name uses the enclosing configuration. Both its parameters and its code
use the inner one, with tail calls confined to strict ordinary bodies. -/
theorem Definition.translate (d : Definition k node core p)
    (inputs : Children r opts cfg path k p name ps program) :
    compile r opts node path cfg tail = output cfg path k core p name ps program := by
  rw [d.delegate]
  cases h : k.standard with
  | some _ => exact d.layout.compile_standard h inputs
  | none => exact d.layout.compile_generator h inputs

theorem Definition.success (d : Definition k node core p)
    (inputs : Children r opts cfg path k p name ps program)
    (labels : validLabelsFor (p.inner cfg k) (p.code k) = true)
    (generator : k.standard = none → validGenerator cfg.strict core = .ok true)
    (allowed : k.standard ≠ none → blocked k p ps program = false)
    (clean : (program.freeBreak || program.freeContinue || !program.namesValid) = false) :
    compile r opts node path cfg tail = .ok (.member (k.member (p.tree cfg k core path) name)) := by
  rw [d.translate inputs]
  unfold output
  rw [labels,clean]
  cases h : k.standard with
  | some op => rw [allowed (by simp [h])]; rfl
  | none => rw [generator h]; rfl

theorem Definition.reject_generator (d : Definition k node core p) (gen : k.standard = none)
    (bad : GeneratorDefinitionAudit.Validation (validGenerator cfg.strict core) = .error gap) :
    compile r opts node path cfg tail = .error gap := by
  rw [d.delegate,d.layout.generator_dispatch gen]
  unfold generatorPiece
  simp only [d.layout.extract gen]
  cases h : validGenerator cfg.strict core with
  | error e => cases e <;> rw [h] at bad <;> cases bad <;> rfl
  | ok v => cases v <;> rw [h] at bad <;> cases bad <;> rfl

theorem Definition.reject_duplicate (d : Definition k node core p) (standard : k.standard = some op)
    (actual : k ≠ .getter)
    (h : ParameterAudit.Compiled r opts (p.inner cfg k) (0::path) k.parameterTag p.formal ps)
    (key : compile r opts p.key (2::path) cfg false = .ok (ClassAudit.keyPart name))
    (labels : validLabelsFor (p.inner cfg k) (p.code k) = true)
    (duplicate : ¬(parameterNames ps).Nodup) :
    compile r opts node path cfg tail = .error .syntaxError := by
  have err : parameters r opts p k (0::path) (p.inner cfg k) false = .error .syntaxError := by
    rw [parameters,ite_eq_right (by simpa using actual),Parts.params]
    apply h.duplicate.mpr
    exact ⟨by cases k <;> first | contradiction | rfl,duplicate⟩
  rw [d.delegate,d.layout.standard standard]
  unfold methodPiece
  rw [key]
  change validLabelsFor {cfg with strict := scriptIsStrict (p.code k) || cfg.strict} (p.code k) =
    true at labels
  change parameters r opts p k (0::path) {cfg with strict := scriptIsStrict (p.code k) || cfg.strict}
    false = _ at err
  simp only [labels,err]
  cases name <;> rfl

end Ecma262.Runtime.MethodDefinitionAudit
