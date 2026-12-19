module

public import Ecma262.Runtime.ExpressionCoverage.Total.Bodies

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site)

theorem generated (site : Site ctx (.production k ts ρ xs)) :
    ∃ c, Retained c k (.production k ts ρ xs) := by
  obtain ⟨_,_,_,_,ok,found,_,_⟩ := site
  obtain ⟨_,_,parsed⟩ := ok.syntaxTree
  exact ⟨_,ModuleCoverage.Expressions.retained parsed found⟩

theorem noJump {cfg : Config} (valid : validLabelsFor cfg x = true) :
    Labels.inspect .nesting x {} = false := by
  have ok := (Bool.and_eq_true_iff.mp valid).1
  exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp ok).2

theorem nesting (site : Site ctx (.production k ts ρ xs)) (kind : k ∈ FunctionBody.kinds) :
    Labels.inspect .nesting (.production k ts ρ xs) {} = false := by
  obtain ⟨_,pass⟩ := generated site
  simp only [FunctionBody.kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  · exact noJump (site.cert.labels (.self _) (.inl rfl))
  · obtain ⟨_,_,_,rfl,_⟩ := oneCall (j := .FunctionBody) (args := [.on .Yield,.off .Await]) pass rfl (by decide) rfl
    exact Bool.or_eq_false_iff.mpr ⟨noJump (site.cert.labels ⟨[0],rfl⟩ (.inl rfl)),rfl⟩
  · obtain ⟨_,_,_,rfl,_⟩ := oneCall (j := .FunctionBody) (args := [.off .Yield,.on .Await]) pass rfl (by decide) rfl
    exact Bool.or_eq_false_iff.mpr ⟨noJump (site.cert.labels ⟨[0],rfl⟩ (.inl rfl)),rfl⟩
  · obtain ⟨_,_,_,rfl,_⟩ := oneCall (j := .FunctionBody) (args := [.on .Yield,.on .Await]) pass rfl (by decide) rfl
    exact Bool.or_eq_false_iff.mpr ⟨noJump (site.cert.labels ⟨[0],rfl⟩ (.inl rfl)),rfl⟩

theorem headerBody (site : Site ctx (.production k ts ρ xs)) (kind : k ∈ FunctionBody.kinds) :
    body Nested.itemTag (.production k ts ρ xs) = true := by
  obtain ⟨_,pass⟩ := generated site
  exact bodyShape pass kind (nesting site kind) (fun _ _ _ => rfl)

end Ecma262.Runtime.ExpressionCoverage.Total
