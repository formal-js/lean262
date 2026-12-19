module

public import Ecma262.Runtime.StatementAudit.Conditional.Checks

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode Declarations StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {n y x : Node} {s : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat}
    {part : ScriptBody} {vs : List Node}

/-- A statement contributes its normal var declarations. The synthetic
block around a direct function has no var declarations to propagate. -/
def contribution (x : Node) : Declarations.Result := do
  if x.symbol == some .Statement then
    return .same {variables := (← scopes x).normal.variables}
  return .same {}

def lowered (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) :
    Syntax.Translation Piece := do
  let piece ← compile r opts x path cfg false
  ScriptSyntax.ifArm cfg (some x) piece

structure Done (r : Realm) (opts : Options) (cfg : Config) (x : Node)
    (path : List Nat) (part : ScriptBody) (vs : List Node) : Prop where
  arm : Arm x
  value : lowered r opts cfg x path = .ok (.body part)
  scope : contribution x = .ok (.same {variables := vs})
  names : namesOf vs = .ok (part.variables.flatMap IR.VarDecl.names)
  noBreak : part.freeBreak = false
  noContinue : part.freeContinue = false

def StatementReady (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) :=
  ∃ body : ScriptBody, compile r opts x path cfg false = .ok (.body body) ∧
    varDeclaredNames x = .ok (body.variables.flatMap IR.VarDecl.names) ∧
    body.freeBreak = false ∧ body.freeContinue = false

theorem ordinary (h : StatementReady r opts cfg (.production .Statement ts ρ xs) path) :
    ∃ part vs, Done r opts cfg (.production .Statement ts ρ xs) path part vs := by
  obtain ⟨b,done,names,br,ct⟩ := h
  unfold varDeclaredNames at names
  cases e : scopes (.production .Statement ts ρ xs) with
  | error => rw [e] at names;contradiction
  | ok scope =>
    rw [e] at names
    refine ⟨b,scope.normal.variables,.statement,?_,?_,names,br,ct⟩
    · rw [lowered,done];rfl
    · simp only [contribution,Node.symbol,beq_self_eq_true,ite_true,e]
      rfl

def syntheticBody (part : ScriptBody) : ScriptBody :=
  let body := ScriptBody.list [part]
  let code := blockCode (blockDecls body) [part.code] true
  {body.nested code with variables := blockVars body}

/-- The Annex B branch is translated with the actual singleton block,
including BlockDeclarationInstantiation and the declaration's own
legacy assignment. Its function binding stays inside that block. -/
theorem synthetic_arm (named : ρ .Default = false) (noReturn : ρ .Return = false)
    (permitted : Permitted cfg)
    (translated : compile r opts (.production .FunctionDeclaration ts ρ xs) path cfg false =
      .ok (.body part)) (vars : part.variables = [.function name create])
    (br : part.freeBreak = false) (ct : part.freeContinue = false) :
    Done r opts cfg (.production .FunctionDeclaration ts ρ xs) path (syntheticBody part) [] := by
  refine ⟨.function named noReturn,?_,rfl,?_,?_,?_⟩
  · rw [lowered,translated]
    unfold Permitted at permitted
    simp only [Bind.bind,Except.bind,ScriptSyntax.ifArm,Option.any,Node.symbol,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true,permitted,block_legacy]
    rfl
  · simp only [syntheticBody,blockVars,ScriptBody.list,List.flatMap_cons,List.flatMap_nil,vars]
    rfl
  · simp [syntheticBody,ScriptBody.nested,ScriptBody.list,br]
  · simp [syntheticBody,ScriptBody.nested,ScriptBody.list,ct]

end Ecma262.Runtime.StatementAudit.Conditional
