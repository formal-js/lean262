module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Control

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}

open StatementAudit.Exceptions (projected terminal permitted)
open DeclarationAudit (children_cons children_nil)

/-- A block, catch, or finally arm exports only ordinary var bindings.
Its lexical declarations remain available for the catch parameter checks. -/
structure Facts (m : Mode) (x : Node) (b : ScriptBody) : Prop where
  exports : ∃ sc, scopes x = .ok sc ∧ While.Exported sc.normal.variables b.variables
  flags : Flags m b

theorem Facts.vars (h : Facts m x b) :
    varDeclaredNames x = .ok (b.variables.flatMap IR.VarDecl.names) := by
  obtain ⟨sc,e,exported⟩ := h.exports
  unfold varDeclaredNames
  rw [e]
  exact exported.2

theorem Facts.bare (f : Facts m (.production .Block us σ ys) b)
    (kind : k = .Catch ∨ k = .Finally) :
    Facts m (.production k ts ρ [.terminal kw,.production .Block us σ ys]) b := by
  obtain ⟨sc,e,vars⟩ := f.exports
  refine ⟨⟨.same sc.normal.onlyVars,?_,vars⟩,f.flags⟩
  rcases kind with rfl|rfl
  all_goals
    change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
    rw [e]; rfl

theorem Facts.bound (f : Facts m (.production .Block us σ ys) b) :
    Facts m (.production .Catch ts ρ [.terminal kw,.terminal lp,.production .CatchParameter vs τ xs,
      .terminal rp,.production .Block us σ ys]) b := by
  obtain ⟨sc,e,vars⟩ := f.exports
  refine ⟨⟨.same sc.normal.onlyVars,?_,vars⟩,f.flags⟩
  change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
  rw [e]; rfl

def Arm (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ b locals, compile r opts x path (ModuleBody.cfg r) false = .ok (.block b locals) ∧
    lexicallyDeclaredNames x = .ok locals ∧ Facts m x b

def Catch (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ b param, compile r opts x path (ModuleBody.cfg r) false = .ok (.handler b param) ∧
    Facts m x b ∧ TryAudit.paramDistinct param

def Finally (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ b, compile r opts x path (ModuleBody.cfg r) false = .ok (.cleanup b) ∧
    Facts m x b

theorem empty_arm (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block ts ρ [.terminal lp,.terminal rp])) :
    Arm r opts m (.production .Block ts ρ [.terminal lp,.terminal rp]) := by
  intro path
  exact ⟨_,_,Blocks.empty ok pos,rfl,⟨⟨.same {},rfl,While.Exported.empty⟩,.any ⟨rfl,rfl⟩⟩⟩

theorem block_arm (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Block ts ρ [.terminal lp,.production .StatementList us σ ys,.terminal rp]))
    (children : Items r opts m (.production .StatementList us σ ys)) :
    Arm r opts m (.production .Block ts ρ [.terminal lp,.production .StatementList us σ ys,.terminal rp]) := by
  intro path
  obtain ⟨ps,code,⟨l,sc,ll,vl⟩,closed,_⟩ := children (1::path)
  have eq : scopes (.production .Block ts ρ [.terminal lp,.production .StatementList us σ ys,.terminal rp]) =
      .ok (.same l.normal) := by
    change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
    rw [sc]; rfl
  refine ⟨_,_,Blocks.body ok pos ⟨_,eq,ll,vl⟩ code,?_,
    ⟨⟨_,eq,While.from_filter (s := ScriptBody.list ps) vl⟩,closed⟩⟩
  unfold lexicallyDeclaredNames
  rw [eq]
  exact ll

def BlockChildren (r : Realm) (opts : Options) (m : Mode) (xs : List Node) : Prop :=
  ∀ ts ρ ys, Node.production .Block ts ρ ys ∈ xs → Arm r opts m (.production .Block ts ρ ys)

theorem cleanup (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .Finally ts ρ xs))
    (arms : BlockChildren r opts m xs) : Finally r opts m (.production .Finally ts ρ xs) := by
  intro path
  obtain ⟨_,found⟩ := pos
  obtain ⟨row,m,h⟩ := projected (Expressions.retained ok.parsed found) (by decide)
  change row ∈ [_] at m
  obtain rfl := List.mem_singleton.mp m
  cases h with
  | word w t =>
    cases t with
    | call _ t =>
      cases t
      obtain ⟨body,locals,done,_,facts⟩ := arms _ _ _ (.tail _ (.head _)) (1::path)
      exact ⟨body,TryAudit.compile_finally (locals := locals)
        (children_cons (terminal w) (children_cons done children_nil)),facts.bare (.inr rfl)⟩

theorem handler (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (pos : Within n (.production .Catch ts ρ xs))
    (arms : BlockChildren r opts m xs) : Catch r opts m (.production .Catch ts ρ xs) := by
  intro path
  obtain ⟨_,found⟩ := pos
  have checked : StatementErrors.checkCatch (r.browser || opts.legacyCatchVar) (.production .Catch ts ρ xs) =
      .ok () := by
    have pass : accepted r opts (ModuleBody.cfg r) (.production .Catch ts ρ xs) = .ok () := by
      simpa [accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures] using
        (AnnexC.module_at ok found).statement
    exact pass
  obtain ⟨row,m,h⟩ := projected (Expressions.retained ok.parsed found) (by decide)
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
              have site := (ExpressionCoverage.Within.child ⟨_,found⟩ (.tail _ (.tail _ (.head _)))).position
              obtain ⟨param,bound,form,bind⟩ := parameter ok supply site (2::path)
              obtain ⟨body,locals,done,lex,facts⟩ :=
                arms _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (4::path)
              have allowed := permitted (param := param) checked bound form lex facts.vars
              refine ⟨body,some param.binding,?_,facts.bound,allowed.1⟩
              refine Eq.trans (TryAudit.compile_catch (p := param) (s := body) (locals := locals)
                checked ?_) (ite_eq_left allowed)
              exact children_cons (terminal kw) (children_cons (terminal lp) (children_cons bind
                (children_cons (terminal rp) (children_cons done children_nil))))
  · cases h with
    | word kw t =>
      cases t with
      | call _ t =>
        cases t
        obtain ⟨body,locals,done,_,facts⟩ := arms _ _ _ (.tail _ (.head _)) (1::path)
        exact ⟨body,none,TryAudit.compile_bare (locals := locals) checked
          (children_cons (terminal kw) (children_cons done children_nil)),facts.bare (.inl rfl),True.intro⟩

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
