module

public import Ecma262.Runtime.ModuleCoverage.Try.Blocks

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Try
open Grammar SourceCode ScriptSyntax LoopAudit
open ExpressionCoverage (Within)
open StatementAudit.Exceptions (projected terminal permitted)
open DeclarationAudit (children_cons children_nil)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source}
    {n : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

theorem checked (ok : Accepted .module (sourceFeatures r opts) src n)
    (site : Site r n (.production .Catch ts ρ xs)) :
    StatementErrors.checkCatch (r.browser || opts.legacyCatchVar) (.production .Catch ts ρ xs) =
      .ok () := by
  obtain ⟨_,found⟩ := site.loc
  have pass : accepted r opts (ModuleBody.cfg r) (.production .Catch ts ρ xs) = .ok () := by
    simpa [accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures] using
      (AnnexC.module_at ok found).statement
  exact pass

/-- The distinction between a direct BindingIdentifier and a pattern is
preserved even for a pattern that produces exactly one name. -/
theorem parameter (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (site : Site r n (.production .CatchParameter ts ρ xs))
    (path : List Nat) :
    ∃ param : TryAudit.Parameter,
      boundNames (.production .CatchParameter ts ρ xs) = .ok param.binding.names ∧
      (StatementErrors.direct (.production .CatchParameter ts ρ xs)
        .BindingIdentifier).isSome = param.simple ∧
      compile r opts (.production .CatchParameter ts ρ xs) path (ModuleBody.cfg r) false =
        .ok param.piece := by
  obtain ⟨row,m,h⟩ := projected (StatementAudit.Bindings.retained site.original) (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call _ t =>
      cases t
      have sub := Bindings.beginSite ok (site.loc.child (.head _)).position supply
      obtain ⟨name,names,code⟩ := sub.id ok (0::path)
      exact ⟨.name name,names,rfl,TryAudit.compile_parameter (p := .name name)
        (children_cons code children_nil)⟩
  · cases h with
    | call _ t =>
      cases t
      have sub := Bindings.beginSite ok (site.loc.child (.head _)).position supply
      obtain ⟨part,names,code⟩ :=
        StatementAudit.BindingPatterns.patternWithin (sub.input ok) sub.here sub.ready (0::path)
      exact ⟨.pattern part,names,rfl,TryAudit.compile_parameter (p := .pattern part)
        (children_cons code children_nil)⟩

theorem finalizer (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (site : Site r n (.production .Finally ts ρ xs))
    (path : List Nat) :
    ∃ body, compile r opts (.production .Finally ts ρ xs) path (ModuleBody.cfg r) false =
      .ok (.cleanup body) ∧ Good body := by
  obtain ⟨row,m,h⟩ := projected (StatementAudit.Bindings.retained site.original) (by decide)
  change row ∈ [_] at m
  obtain rfl := List.mem_singleton.mp m
  cases h with
  | word w t =>
    cases t with
    | call _ t =>
      cases t
      obtain ⟨body,locals,done,_,_,flags⟩ := arm ok supply
        (site.child (i := 1) (by decide) rfl) (1::path)
      exact ⟨body,TryAudit.compile_finally (locals := locals)
        (children_cons (terminal w) (children_cons done children_nil)),flags⟩

theorem handler (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (site : Site r n (.production .Catch ts ρ xs))
    (path : List Nat) :
    ∃ body param, compile r opts (.production .Catch ts ρ xs) path (ModuleBody.cfg r) false =
      .ok (.handler body param) ∧ Good body ∧ TryAudit.paramDistinct param := by
  obtain ⟨row,m,h⟩ := projected (StatementAudit.Bindings.retained site.original) (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | word kw t =>
      cases t with
      | word lp t =>
        cases t with
        | call _ t =>
          cases t with
          | word rp t =>
            cases t with
            | call _ t =>
              cases t
              obtain ⟨param,bound,form,bind⟩ := parameter ok supply
                (site.child (i := 2) (by decide) rfl) (2::path)
              obtain ⟨body,locals,done,lex,vars,flags⟩ := arm ok supply
                (site.child (i := 4) (by decide) rfl) (4::path)
              have allowed := permitted (param := param) (checked ok site) bound form lex vars
              refine ⟨body,some param.binding,?_,flags,allowed.1⟩
              refine Eq.trans (TryAudit.compile_catch (p := param) (s := body) (locals := locals)
                (checked ok site) ?_) (ite_eq_left allowed)
              exact children_cons (terminal kw) (children_cons (terminal lp) (children_cons bind
                (children_cons (terminal rp) (children_cons done children_nil))))
  · cases h with
    | word kw t =>
      cases t with
      | call _ t =>
        cases t
        obtain ⟨body,locals,done,_,_,flags⟩ := arm ok supply
          (site.child (i := 1) (by decide) rfl) (1::path)
        exact ⟨body,none,TryAudit.compile_bare (locals := locals) (checked ok site)
          (children_cons (terminal kw) (children_cons done children_nil)),flags,True.intro⟩

end Ecma262.Runtime.ModuleCoverage.Try
