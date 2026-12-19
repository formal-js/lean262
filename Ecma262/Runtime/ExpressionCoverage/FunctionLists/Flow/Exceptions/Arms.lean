module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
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

theorem parameter (s : Site ctx root (.production .CatchParameter ts ρ xs)) (path : List Nat) :
    ∃ param : TryAudit.Parameter,
      boundNames (.production .CatchParameter ts ρ xs) = .ok param.binding.names ∧
      (StatementErrors.direct (.production .CatchParameter ts ρ xs) .BindingIdentifier).isSome =
        param.simple ∧
      compile ctx.realm ctx.opts (.production .CatchParameter ts ρ xs) path ctx.cfg false =
        .ok param.piece := by
  obtain ⟨row,m,h⟩ := projected s.input.generated (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ z =>
    cases z
    obtain ⟨name,bound,compiled⟩ := (down s (by decide) (.head _)).id (0::path)
    exact ⟨.name name,bound,rfl,TryAudit.compile_parameter (p := .name name)
      (children_cons compiled children_nil)⟩
  · cases h with | call _ z =>
    cases z
    have a := down s (by decide) (.head _)
    obtain ⟨part,bound,compiled⟩ := StatementAudit.BindingPatterns.patternWithin a.input a.here a.ready (0::path)
    exact ⟨.pattern part,bound,rfl,TryAudit.compile_parameter (p := .pattern part)
      (children_cons compiled children_nil)⟩

theorem terminal (token : Stream) (i : Nat) :
    Node.fold (compileNode r opts) (.terminal token) (i::path) cfg tail = .ok (.word (spelling token)) :=
  rfl

private theorem bare_parts {ns : List JSString}
    (kind : k = .Catch ∨ k = .Finally) (word : spelling kw = w)
    (done : compile r opts x (1::path) cfg tail = .ok (.block p ns)) :
    pieces r opts k [.terminal kw,x] path cfg tail = .ok [.word w,.block p ns] := by
  have last : Tail.child k [.terminal kw,x] 1 = true := by rcases kind with rfl|rfl <;> rfl
  unfold compile at done
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
    List.mapM_nil,Nat.reduceAdd,last,Bool.and_true,Bool.true_and,done,terminal,word]
  rcases kind with rfl|rfl <;> rfl

theorem catch_parts {ns : List JSString} {param : TryAudit.Parameter}
    (word : spelling kw = [99,97,116,99,104]) (left : spelling lp = [40]) (right : spelling rp = [41])
    (bind : compile r opts x (2::path) cfg false = .ok param.piece)
    (done : compile r opts y (4::path) cfg tail = .ok (.block p ns)) :
    pieces r opts .Catch [.terminal kw,.terminal lp,x,.terminal rp,y] path cfg tail =
      .ok (TryAudit.CatchParts (some param) p ns) := by
  have a : Tail.child .Catch [.terminal kw,.terminal lp,x,.terminal rp,y] 2 = false := rfl
  have b : Tail.child .Catch [.terminal kw,.terminal lp,x,.terminal rp,y] 4 = true := rfl
  unfold compile at done bind
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    Nat.reduceAdd,a,b,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,bind,done,terminal,word,left,right]
  rfl

theorem finalizer (granted : dup = true → Permits ctx root)
    (site : Site ctx root (.production .Finally ts ρ xs))
    (yes : finallyTest dup (.production .Finally ts ρ xs) = true)
    (ih : Children ctx root allow (armLists (.production .Finally ts ρ xs)))
    (path : List Nat) (tail : Bool) :
    ∃ p, compile ctx.realm ctx.opts (.production .Finally ts ρ xs) path ctx.cfg tail = .ok (.cleanup p) ∧
      Facts allow (.production .Finally ts ρ xs) p := by
  obtain ⟨row,m,h⟩ := projected site.input.generated (by decide)
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  cases h with | word w next =>
  cases next with | call _ z =>
  cases z
  obtain ⟨p,ns,body⟩ := block granted (down site (by decide) (.tail _ (.head _))) yes ih (1::path) tail
  exact ⟨_,TryAudit.compile_finally (locals := ns) (bare_parts (.inr rfl) w body.run),body.facts.wrap rfl⟩

private theorem permitted {pt bt : Stream} {π β : Env} {param : TryAudit.Parameter}
    {locals vars : List JSString}
    (checked : StatementErrors.checkCatch false (.production .Catch ts ρ
      [.terminal kw,.terminal lp,.production .CatchParameter pt π xs,.terminal rp,
        .production .Block bt β ys]) = .ok ())
    (bound : boundNames (.production .CatchParameter pt π xs) = .ok param.binding.names)
    (form : (StatementErrors.direct (.production .CatchParameter pt π xs)
      .BindingIdentifier).isSome = param.simple)
    (lex : lexicallyDeclaredNames (.production .Block bt β ys) = .ok locals)
    (var : varDeclaredNames (.production .Block bt β ys) = .ok vars) (legacy : Bool) :
    TryAudit.allowed legacy param.simple param.binding.names locals vars := by
  have eq := TryAudit.early (ts := ts) (ρ := ρ) (kw := .terminal kw)
      (lp := .terminal lp) (rp := .terminal rp) false bound lex var
  rw [form] at eq
  unfold TryAudit.catchNode at eq
  rw [checked] at eq
  split at eq <;> try contradiction
  rename_i ok
  exact ⟨ok.1,ok.2.1,.inr (ok.2.2.resolve_left (by simp))⟩

theorem handler (granted : dup = true → Permits ctx root)
    (site : Site ctx root (.production .Catch ts ρ xs))
    (yes : catchTest dup (.production .Catch ts ρ xs) = true)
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
    simp only [catchTest,Bool.and_eq_true_iff] at yes
    obtain ⟨p,locals,body⟩ := block granted
      (down site (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) yes.1 ih (4::path) tail
    have checked := yes.2
    split at checked <;> try contradiction
    rename_i passed
    have allowed := permitted (param := param) passed bound form body.names body.facts.names
      (ctx.realm.browser || ctx.opts.legacyCatchVar)
    refine ⟨p,some param.binding,?_,body.facts.wrap rfl,allowed.1⟩
    exact (TryAudit.catch_checked (p := param) bound form body.names body.facts.names
      (catch_parts word left right bind body.run)).trans (ite_eq_left allowed)
  · cases h with | word word next =>
    cases next with | call _ z =>
    cases z
    simp only [catchTest,Bool.and_eq_true_iff] at yes
    have test := yes.1
    obtain ⟨p,ns,body⟩ := block granted (down site (by decide) (.tail _ (.head _))) test ih (1::path) tail
    exact ⟨_,none,TryAudit.compile_bare (locals := ns) rfl (bare_parts (.inl rfl) word body.run),
      body.facts.wrap rfl,trivial⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
