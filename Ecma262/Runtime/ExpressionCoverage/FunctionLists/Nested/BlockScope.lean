module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.ClassChildren

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
open Grammar SourceCode AnnexC StrictMode ScriptSyntax LoopAudit
open StatementAudit
open LegacyAudit (Pass)
open Flow (Aligned AtMode outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {ctx : Context} {x y n root : Node} {f : ParameterAudit.Frame} {path : List Nat}
  {entry : Entry} {src : Source} {d : Hoistable.Form}
open Declarations
open StatementAudit.Blocks (Normal lex vars)
variable {ts : Stream} {ρ : Env} {xs : List Node} {id : JSString} {k : NT}

def InBlock (ctx : Context) (x : Node) : Prop :=
  (∃ ts ρ xs, x = .production .StatementListItem ts ρ xs) ∧
    ∀ path tail, ∃ p, FunctionLists.Blocks.Element ctx x path tail p ∧ p.usingDecl = false

theorem normalClass (shape : StatementAudit.Classes.Item y (.production .ClassDeclaration ts ρ xs))
    (bound : boundNames (.production .ClassDeclaration ts ρ xs) = .ok [id]) (p : ScriptBody)
    (lexical : p.lexical = [⟨id,false⟩]) (variables : p.variables = []) (scope : p.blockScope = none) :
    Normal y [p] := by
  obtain ⟨_,_,us,σ,rfl⟩ := shape
  have names : boundNames (StatementAudit.Classes.decl us σ (.production .ClassDeclaration ts ρ xs)) = .ok [id] := bound
  refine ⟨_,rfl,?_,?_⟩
  · change namesOf [StatementAudit.Classes.decl us σ (.production .ClassDeclaration ts ρ xs)] = _
    simp only [namesOf,List.mapM_cons,List.mapM_nil,names]
    simp [lex,blockNames,ScriptBody.list,blockDecls,scope,lexical,blockFunctions,variables]
  · simp [vars,blockVars,ScriptBody.list,variables];rfl

theorem normalFunction (shape : Hoistable.Item y (.production k ts ρ xs)) (m : k ∈ Hoistable.kinds)
    (bound : boundNames (.production k ts ρ xs) = .ok [id]) (p : ScriptBody)
    (lexical : p.lexical = []) (variables : ∃ create, p.variables = [.function id create])
    (scope : p.blockScope = none) : Normal y [p] := by
  obtain ⟨a,b,us,σ,vs,τ,rfl⟩ := shape
  have data : ∃ sc z, Declarations.scopes (Hoistable.item a b
      (Hoistable.decl us σ (Hoistable.hoist vs τ (.production k ts ρ xs)))) = .ok sc ∧
      sc.normal.lexicalSources = [z] ∧ boundNames z = .ok [id] ∧ sc.normal.variables = [] := by
    simp only [Hoistable.kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl,rfl,bound,rfl⟩
  obtain ⟨sc,z,eq,names,named,vs⟩ := data
  obtain ⟨make,decl⟩ := variables
  refine ⟨sc,eq,?_,?_⟩
  · rw [names]
    simp only [namesOf,List.mapM_cons,List.mapM_nil,named]
    simp [lex,blockNames,ScriptBody.list,blockDecls,scope,lexical,blockFunctions,decl]
  · rw [vs];simp [vars,blockVars,ScriptBody.list,decl];rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested
