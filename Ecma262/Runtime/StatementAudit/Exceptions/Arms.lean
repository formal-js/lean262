module

public import Ecma262.Runtime.StatementAudit.Exceptions.Sites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Exceptions
open Grammar Declarations ScriptSyntax LoopAudit SourceCode
open Bindings (Retained)
open DeclarationAudit (children_cons children_nil)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node} {s : Site}
    {nt : NT} {ts us pt bt kw lp rp : Stream} {ρ σ π β : Env} {xs ys : List Node}
    {path : List Nat} {body : ScriptBody} {names : List JSString}

theorem terminal (word : spelling ts = w) :
    DeclarationAudit.compile r opts cfg path (.terminal ts) = .ok (.word w) := by
  rw [DeclarationAudit.terminal,word]

def Facts (x : Node) (body : ScriptBody) : Prop :=
  varDeclaredNames x = .ok (body.variables.flatMap IR.VarDecl.names) ∧
    body.freeBreak = false ∧ body.freeContinue = false

theorem Facts.scoped (facts : Facts x body) :
    ∃ sc, scopes x = .ok sc ∧ namesOf sc.normal.variables = .ok (body.variables.flatMap IR.VarDecl.names) := by
  have eq := facts.1
  unfold varDeclaredNames at eq
  cases h : scopes x with
  | ok sc => rw [h] at eq; exact ⟨_,rfl,eq⟩
  | error => rw [h] at eq; contradiction

theorem Facts.bare (facts : Facts (.production .Block us σ ys) body)
    (kind : nt = .Catch ∨ nt = .Finally) :
    Facts (.production nt ts ρ [.terminal kw,.production .Block us σ ys]) body := by
  obtain ⟨sc,eq,h⟩ := facts.scoped
  refine ⟨?_,facts.2⟩
  rcases kind with rfl|rfl
  all_goals
    change (do
      let inner : Scopes ← (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result)
      namesOf inner.normal.variables : ModuleResult _) = _
    rw [eq]; exact h

theorem Facts.bound (facts : Facts (.production .Block us σ ys) body) :
    Facts (.production .Catch ts ρ [.terminal kw,.terminal lp,.production .CatchParameter pt π xs,
      .terminal rp,.production .Block us σ ys]) body := by
  obtain ⟨sc,eq,h⟩ := facts.scoped
  refine ⟨?_,facts.2⟩
  change (do
    let inner : Scopes ← (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result)
    namesOf inner.normal.variables : ModuleResult _) = _
  rw [eq]; exact h

theorem parameter (ok : Accepted .script (sourceFeatures r opts) src n)
    (site : Visit r opts n s (.production .CatchParameter ts ρ xs) path)
    (p : Retained (base r) .CatchParameter (.production .CatchParameter ts ρ xs))
    (bound : boundNames (.production .CatchParameter ts ρ xs) = .ok names) :
    ∃ param : TryAudit.Parameter, names = param.binding.names ∧
      (StatementErrors.direct (.production .CatchParameter ts ρ xs) .BindingIdentifier).isSome =
        param.simple ∧
      compile r opts (.production .CatchParameter ts ρ xs) path (config r (base r) n) false =
        .ok param.piece := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call _ t =>
      cases t
      obtain ⟨name,rfl,compiled⟩ := (site.down (i := 0) (by decide) rfl).identifier ok bound
      exact ⟨.name name,rfl,rfl,TryAudit.compile_parameter (p := .name name)
        (children_cons compiled children_nil)⟩
  · cases h with
    | call pat t =>
      cases t
      obtain ⟨part,eq,compiled⟩ := site.child (i := 0) (by decide) rfl pat
      have namesEq := Except.ok.inj (bound.symm.trans eq)
      exact ⟨.pattern part,namesEq,rfl,TryAudit.compile_parameter (p := .pattern part)
        (children_cons compiled children_nil)⟩

theorem finalizer (site : Visit r opts n s (.production .Finally ts ρ xs) path)
    (p : Retained (base r) .Finally (.production .Finally ts ρ xs)) :
    ∃ body, compile r opts (.production .Finally ts ρ xs) path (config r (base r) n) false =
      .ok (.cleanup body) ∧ Facts (.production .Finally ts ρ xs) body := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_] at m
  obtain rfl := List.mem_singleton.mp m
  cases h with
  | word w t =>
    cases t with
    | call block t =>
      cases t
      obtain ⟨body,locals,done,_,rest⟩ := site.child (i := 1) (by decide) rfl block
      exact ⟨body,TryAudit.compile_finally (locals := locals)
        (children_cons (terminal w) (children_cons done children_nil)),
        Facts.bare rest (.inr rfl)⟩

private theorem paramKnown
    (checked : StatementErrors.checkCatch legacy (.production .Catch ts ρ
      [.terminal kw,.terminal lp,.production .CatchParameter pt π xs,.terminal rp,
        .production .Block bt β ys]) = .ok ()) :
    ∃ names, boundNames (.production .CatchParameter pt π xs) = .ok names := by
  cases bound : boundNames (.production .CatchParameter pt π xs) with
  | ok => exact ⟨_,rfl⟩
  | error => simp only [StatementErrors.checkCatch,bound,Bind.bind,Except.bind] at checked; contradiction

theorem permitted {param : TryAudit.Parameter} {locals vars : List JSString}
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
  split at eq
  · assumption
  · contradiction

theorem handler (ok : Accepted .script (sourceFeatures r opts) src n)
    (site : Visit r opts n s (.production .Catch ts ρ xs) path)
    (p : Retained (base r) .Catch (.production .Catch ts ρ xs)) :
    ∃ body param, compile r opts (.production .Catch ts ρ xs) path (config r (base r) n) false =
      .ok (.handler body param) ∧ Facts (.production .Catch ts ρ xs) body ∧
      TryAudit.paramDistinct param := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | word kw t =>
      cases t with
      | word lp t =>
        cases t with
        | call binding t =>
          cases t with
          | word rp t =>
            cases t with
            | call block t =>
              cases t
              have checked := site.catch_checked ok
              obtain ⟨names,bound⟩ := paramKnown checked
              obtain ⟨param,rfl,form,bind⟩ := parameter ok
                (site.down (i := 2) (by decide) rfl) binding bound
              obtain ⟨body,locals,done,lex,vars,flags⟩ := site.child (i := 4) (by decide) rfl block
              have allowed := permitted (param := param) checked bound form lex vars
              refine ⟨body,some param.binding,?_,Facts.bound ⟨vars,flags⟩,allowed.1⟩
              refine Eq.trans (TryAudit.compile_catch (p := param) (s := body) (locals := locals)
                checked ?_) (ite_eq_left allowed)
              exact children_cons (terminal kw) (children_cons (terminal lp) (children_cons bind
                (children_cons (terminal rp) (children_cons done children_nil))))
  · cases h with
    | word kw t =>
      cases t with
      | call block t =>
        cases t
        obtain ⟨body,locals,done,_,rest⟩ := site.child (i := 1) (by decide) rfl block
        exact ⟨body,none,TryAudit.compile_bare (locals := locals) (site.catch_checked ok)
          (children_cons (terminal kw) (children_cons done children_nil)),
          Facts.bare rest (.inl rfl),True.intro⟩

end Ecma262.Runtime.StatementAudit.Exceptions
