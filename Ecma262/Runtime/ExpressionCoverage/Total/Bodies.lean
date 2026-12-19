module

public import Ecma262.Runtime.ExpressionCoverage.Total.Lists

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
variable {test : Node → Bool}

theorem oneCall {args : List Argument}
    (p : Retained c k (.production k ts ρ xs)) (syn : LexicalAudit.syntactic k)
    (stable : k ∉ replaced) (shape : rows c k = [[.call j args]]) :
    ∃ us σ ys, xs = [.production j us σ ys] ∧ Retained c j (.production j us σ ys) := by
  obtain ⟨_,m,h⟩ := row p syn stable
  rw [shape,List.mem_singleton] at m
  cases m
  cases h with
  | call inner rest => cases rest;exact ⟨_,_,_,rfl,inner⟩

theorem optionalList {args : List Argument}
    (p : Retained c k (.production k ts ρ xs)) (syn : LexicalAudit.syntactic k)
    (stable : k ∉ replaced) (shape : rows c k = [[],[.call .StatementList args]]) :
    xs = [] ∨ ∃ us σ ys, xs = [.production .StatementList us σ ys] ∧
      Retained c .StatementList (.production .StatementList us σ ys) := by
  obtain ⟨_,m,h⟩ := row p syn stable
  simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h; exact .inl rfl
  · cases h with
    | call inner rest => cases rest;exact .inr ⟨_,_,_,rfl,inner⟩

theorem ordinaryBody (p : Retained c .FunctionBody (.production .FunctionBody ts ρ xs))
    (safe : Labels.inspect .nesting (.production .FunctionBody ts ρ xs) {} = false)
    (given : AllItems c test {} (.production .FunctionBody ts ρ xs)) :
    FunctionLists.ordinary test (.production .FunctionBody ts ρ xs) = true := by
  obtain ⟨_,_,_,rfl,wrapper⟩ := oneCall (j := .FunctionStatementList)
    (args := [.pass .Yield,.pass .Await]) p rfl (by decide) rfl
  rcases optionalList (args := [.pass .Yield,.pass .Await,.on .Return]) wrapper rfl (by decide) rfl with
    empty|⟨us,σ,ys,eq,sub⟩
  · cases empty; rfl
  · cases eq
    change ((Labels.inspect .nesting (.production .StatementList us σ ys) {} || false) || false) = false at safe
    simp only [Bool.or_false] at safe
    exact listShape sub safe (given.down ⟨[0,0],rfl⟩)

theorem bodyShape (p : Retained c k (.production k ts ρ xs)) (tag : k ∈ FunctionBody.kinds)
    (safe : Labels.inspect .nesting (.production k ts ρ xs) {} = false)
    (given : AllItems c test {} (.production k ts ρ xs)) :
    body test (.production k ts ρ xs) = true := by
  simp only [FunctionBody.kinds,List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with rfl|rfl|rfl|rfl
  · exact ordinaryBody p safe given
  · obtain ⟨_,_,_,rfl,sub⟩ := oneCall (j := .FunctionBody) (args := [.on .Yield,.off .Await]) p rfl (by decide) rfl
    exact ordinaryBody sub (Bool.or_eq_false_iff.mp safe).1 (given.down ⟨[0],rfl⟩)
  · obtain ⟨_,_,_,rfl,sub⟩ := oneCall (j := .FunctionBody) (args := [.off .Yield,.on .Await]) p rfl (by decide) rfl
    exact ordinaryBody sub (Bool.or_eq_false_iff.mp safe).1 (given.down ⟨[0],rfl⟩)
  · obtain ⟨_,_,_,rfl,sub⟩ := oneCall (j := .FunctionBody) (args := [.on .Yield,.on .Await]) p rfl (by decide) rfl
    exact ordinaryBody sub (Bool.or_eq_false_iff.mp safe).1 (given.down ⟨[0],rfl⟩)

end Ecma262.Runtime.ExpressionCoverage.Total
