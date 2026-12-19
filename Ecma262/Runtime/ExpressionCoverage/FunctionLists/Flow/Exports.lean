module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks.Compiler
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Iteration

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}


/-- A statement exports only var-scoped declarations. In particular no
block-local function or resource is carried across a block boundary. -/
structure Exports (allow : Bool) (x : Node) (p : ScriptBody) : Prop where
  source : ∃ ds, scopes x = .ok (.same {variables := ds}) ∧
    namesOf ds = .ok (p.variables.flatMap IR.VarDecl.names)
  lex : p.lexical = []
  localScope : p.blockScope.getD [] = []
  noResource : p.usingDecl = false
  vars : blockVars p = p.variables
  clear : allow = false → p.freeBreak = false ∧ p.freeContinue = false

def only (s : Declarations.Result) : Declarations.Result := do
  return .same (← s).normal.onlyVars

def both (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

theorem Exports.single (h : Exports allow x p) (eq : scopes y = only (only (scopes x))) (run : IR.Stmt) :
    Exports allow y (p.nested run) := by
  obtain ⟨ds,sc,ns⟩ := h.source
  refine ⟨⟨ds,?_,ns⟩,rfl,rfl,rfl,h.vars,fun off => ?_⟩
  · rw [eq,sc]; rfl
  · exact h.clear off

theorem Exports.double (h : Exports allow x p) (k : Exports allow y q)
    (eq : scopes z = only (both (only (scopes x)) (only (scopes y)))) (run : IR.Stmt) :
    Exports allow z ((ScriptBody.list [p,q]).nested run) := by
  obtain ⟨ds,sc,ns⟩ := h.source
  obtain ⟨es,sc',ns'⟩ := k.source
  refine ⟨⟨ds++es,?_,?_⟩,rfl,rfl,rfl,?_,fun off => ?_⟩
  · rw [eq,sc,sc']; rfl
  · simpa [ScriptBody.list,ScriptBody.nested] using StatementAudit.names_append ns ns'
  · have a := h.vars
    have b := k.vars
    unfold blockVars at *
    simp only [ScriptBody.list,ScriptBody.nested,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filter_append,a,b]
  · obtain ⟨l,c⟩ := h.clear off
    obtain ⟨l',c'⟩ := k.clear off
    simp [ScriptBody.list,ScriptBody.nested,l,c,l',c']

theorem Exports.loop (h : Exports true x p) (eq : scopes y = only (only (scopes x))) (run : IR.Labelled) :
    Exports allow y (loopBody run p.variables) := by
  obtain ⟨ds,sc,ns⟩ := h.source
  refine ⟨⟨ds,?_,ns⟩,rfl,rfl,rfl,h.vars,fun _ => ⟨rfl,rfl⟩⟩
  rw [eq,sc]; rfl

theorem Exports.block (h : Normal (.production .Block ws υ xs) ps)
    (safe : allow = false → StatementAudit.Blocks.Closed ps) :
    Exports allow (.production .Statement us σ [.production .BlockStatement vs τ [.production .Block ws υ xs]])
      (result web ps) := by
  obtain ⟨sc,eq,_,names⟩ := h
  refine ⟨⟨sc.normal.variables,?_,names⟩,rfl,rfl,rfl,?_,fun off => (safe off).flags⟩
  · change only (scopes (.production .Block ws υ xs)) = _
    rw [eq]; rfl
  · simp only [blockVars,result,List.filter_filter,Bool.and_self]

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
