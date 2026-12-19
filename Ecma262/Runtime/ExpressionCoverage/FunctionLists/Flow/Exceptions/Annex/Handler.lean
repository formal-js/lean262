module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Exceptions (projected)
open DeclarationAudit (children_cons children_nil)
open StaticSeries (Site)

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {root x y : Node} {k : NT} {ts us kw lp rp : Stream} {ρ σ : Env}
    {xs ys : List Node} {path : List Nat} {tail allow : Bool} {p : ScriptBody}
    {r : Realm} {opts : Options} {cfg : Config} {locals w : List Nat}

private theorem permitted {legacy : Bool} {pt bt : Stream} {π β : Env} {param : TryAudit.Parameter}
    {locals vars : List JSString}
    (checked : StatementErrors.checkCatch legacy (.production .Catch ts ρ
      [.terminal kw,.terminal lp,.production .CatchParameter pt π xs,.terminal rp,
        .production .Block bt β ys]) = .ok ())
    (bound : boundNames (.production .CatchParameter pt π xs) = .ok param.binding.names)
    (form : (StatementErrors.direct (.production .CatchParameter pt π xs)
      .BindingIdentifier).isSome = param.simple)
    (lex : lexicallyDeclaredNames (.production .Block bt β ys) = .ok locals)
    (var : varDeclaredNames (.production .Block bt β ys) = .ok vars) :
    TryAudit.allowed legacy param.simple param.binding.names locals vars := by
  have eq := TryAudit.early (ts := ts) (ρ := ρ) (kw := .terminal kw)
      (lp := .terminal lp) (rp := .terminal rp) legacy bound lex var
  rw [form] at eq
  unfold TryAudit.catchNode at eq
  rw [checked] at eq
  split at eq <;> try contradiction
  assumption

private theorem simple_block {pt : Stream} {π : Env}
    (yes : simple dup (.production .Catch ts ρ [.terminal kw,.terminal lp,
      .production .CatchParameter pt π xs,.terminal rp,y]) = true) : blockTest dup y = true := by
  unfold simple at yes
  split at yes
  · rename_i equality
    cases equality
    exact (Bool.and_eq_true_iff.mp yes).1
  · contradiction

/-- Recover the precise host-specific permission for this catch. The catch
parameter still participates in the lexical-name conflict check. -/
theorem handler (granted : dup = true → Permits ctx root)
    (licensed : Checked ctx root) (site : Site ctx root (.production .Catch ts ρ xs))
    (yes : simple dup (.production .Catch ts ρ xs) = true)
    (ih : Children ctx root allow (armLists (.production .Catch ts ρ xs)))
    (path : List Nat) (tail : Bool) :
    ∃ p param, compile ctx.realm ctx.opts (.production .Catch ts ρ xs) path ctx.cfg tail =
      .ok (.handler p param) ∧ Facts allow (.production .Catch ts ρ xs) p ∧ TryAudit.paramDistinct param := by
  obtain ⟨row,m,h⟩ := projected site.input.generated (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word word next =>
    cases next with | word left next =>
    cases next with | call _ next =>
    cases next with | word right next =>
    cases next with | call _ z =>
    cases z
    obtain ⟨param,bound,form,bind⟩ := parameter
      (down site (by decide) (.tail _ (.tail _ (.head _)))) (2::path)
    obtain ⟨p,locals,body⟩ := block granted
      (down site (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (simple_block yes) ih (4::path) tail
    have allowed := permitted (param := param) (licensed site.here) bound form body.names body.facts.names
    refine ⟨p,some param.binding,?_,body.facts.wrap rfl,allowed.1⟩
    exact (TryAudit.catch_checked (p := param) bound form body.names body.facts.names
      (Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.catch_parts word left right bind body.run)).trans (ite_eq_left allowed)
  · cases h with | word word next =>
    cases next with | call _ z =>
    cases z
    contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
