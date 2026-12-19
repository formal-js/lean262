module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Parts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar ScriptSyntax

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {node : Node} {k : Kind} {p : Parts} {params : List Parameter} {program : ScriptBody}

def declaration (t : OrdinaryFunctionSyntax) (name : Option JSString) : ScriptBody :=
  {code := .empty,variables := [.function (name.getD syntheticDefault) (.generator t name)]}

def expression (t : OrdinaryFunctionSyntax) (name : Option JSString) : Syntax.Expr :=
  {code := .generator t name, functionDefinition := true}

def result (k : Kind) (t : OrdinaryFunctionSyntax) (name : Option JSString) : Piece :=
  if k.declaration then .body (declaration t name) else .expr (expression t name)

def Child (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (p : Parts)
    (params : List Parameter) (body : ScriptBody) : Prop :=
  p.params.fold (ScriptSyntax.compileNode r opts) (0::path) (p.inner cfg) false = .ok (.params params) ∧
  p.body.fold (ScriptSyntax.compileNode r opts) (1::path) (p.inner cfg) false = .ok (.body body)

def permits (cfg : Config) (p : Parts) (program : ScriptBody) : Syntax.Translation Unit := do
  unless validLabelsFor (p.inner cfg) p.body do throw (labelError p.body)
  if program.freeBreak || program.freeContinue || !program.namesValid then throw .syntaxError
  if let some name := p.binding then
    unless validIdentifier (p.inner cfg).strict cfg.moduleGoal name do throw .syntaxError
    if p.name.isNone then throw .stringLimit

def Validation (v : ModuleResult Bool) : Syntax.Translation Unit :=
  match v with
  | .error .syntaxError | .ok false => .error .syntaxError
  | .error .stringLimit => .error .stringLimit
  | .error (.invalidTree nt) => .error (.unsupported nt)
  | .ok true => .ok ()

def check (cfg : Config) (node : Node) (p : Parts) (program : ScriptBody) : Syntax.Translation Unit :=
  do Validation (validGenerator cfg.strict node); permits cfg p program

/-- An invalid generator is rejected before translating any parameter
initializer or body, independent of the child compiler. -/
theorem Layout.reject (layout : Layout k node p)
    (bad : Validation (validGenerator cfg.strict node) = .error gap) :
    node.fold (ScriptSyntax.compileNode r opts) path cfg tail = .error gap := by
  rw [layout.compileNode]
  unfold generatorPiece
  rw [layout.extract]
  cases h : validGenerator cfg.strict node with
  | error e => cases e <;> rw [h] at bad <;> cases bad <;> rfl
  | ok v => cases v <;> rw [h] at bad <;> cases bad <;> rfl

private theorem assembled (layout : Layout k node p)
    (accepted : validGenerator cfg.strict node = .ok true)
    (typed : Child r opts cfg path p params program) :
    generatorPiece path cfg node (Node.foldChildren (compileNode r opts) node.children) =
      (permits cfg p program).map (fun _ => result k (p.syntaxTree k cfg node path) p.name) := by
  obtain ⟨ps,body⟩ := typed
  have ordered := layout.inputs r opts
  unfold generatorPiece
  simp only [layout.extract,accepted,ordered,standalone,binding]
  change (do
    unless validLabelsFor (p.inner cfg) p.body do throw (labelError p.body)
    let .params _ ← p.params.fold (ScriptSyntax.compileNode r opts) (0::path) (p.inner cfg) false
      | throw (.unsupported p.params.symbol)
    let .body program ← p.body.fold (ScriptSyntax.compileNode r opts) (1::path) (p.inner cfg) false
      | throw (.unsupported p.body.symbol)
    if program.freeBreak || program.freeContinue || !program.namesValid then throw .syntaxError
    if let some name := p.binding then
      unless validIdentifier (p.inner cfg).strict cfg.moduleGoal name do throw .syntaxError
      if p.name.isNone then throw .stringLimit
    if let .declaration _ := (p.generator k).form then
      return .body (declaration (p.syntaxTree k cfg node path) p.name)
    return .expr (expression (p.syntaxTree k cfg node path) p.name) :
    Syntax.Translation Piece) = _
  rw [ps,body]
  unfold permits
  cases validLabelsFor (p.inner cfg) p.body <;> try rfl
  dsimp only [Bind.bind,Except.bind,ite_true]
  cases (program.freeBreak || program.freeContinue || !program.namesValid) <;> try rfl
  cases d : k.declaration <;> simp only [Parts.generator,Kind.form,d,result,↓reduceIte,Bool.false_eq_true]
  all_goals
    cases p.binding with
    | none => rfl
    | some name =>
      dsimp only
      cases validIdentifier (p.inner cfg).strict cfg.moduleGoal name <;> cases p.name.isNone <;> rfl

theorem Layout.compile (layout : Layout k node p) (typed : Child r opts cfg path p params program) :
    node.fold (ScriptSyntax.compileNode r opts) path cfg tail =
      (check cfg node p program).map (fun _ => result k (p.syntaxTree k cfg node path) p.name) := by
  cases e : validGenerator cfg.strict node with
  | error err =>
    cases err <;> unfold check <;> rw [e] <;>
      exact layout.reject (by rw [e]; rfl)
  | ok flag =>
    cases flag with
    | false =>
      unfold check
      rw [e]
      exact layout.reject (by rw [e]; rfl)
    | true =>
      rw [layout.compileNode,assembled layout e typed]
      unfold check
      rw [e]
      rfl

theorem source (k : Kind) (d : ASI.RefinedText c k.goal args text node) :
    ∃ p, Layout k node p ∧ GeneratorDefinition.ofNode node = .ok (p.generator k) ∧
      ∀ r opts cfg path params program, Child r opts cfg path p params program →
        translateBody r cfg opts node path =
          (check cfg node p program).map (fun _ => result k (p.syntaxTree k cfg node path) p.name) := by
  obtain ⟨p,layout⟩ := (fromText k d).layout
  refine ⟨p,layout,layout.extract,?_⟩
  intro r opts cfg path params program typed
  unfold translateBody
  rw [d.ready]
  exact layout.compile typed

end Ecma262.Runtime.GeneratorDefinitionAudit
