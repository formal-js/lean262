module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

variable {ext : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

open StatementAudit.Blocks (result legacy)
open StatementAudit.Exceptions (projected)
open Exceptions (Code Facts terminal parameter down blockTest catchTest finallyTest blockLists armLists)

variable {w : List Nat}

/-- Keep names and all open breaks. Only a continue must still belong
to an iteration, even in a finally block that overrides a pending jump. -/
def Rows (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ ps, Blocks.Rows ctx x path tail ps true ∧
    (allow = false → (ScriptBody.list ps).freeContinue = false)

def Children (ctx : Context) (root : Node) (allow : Bool) (ls : List Node) :=
  ∀ y ∈ ls, Within root y → Valid ctx y → ∀ path tail, Rows ctx allow y path tail

theorem armBlock (granted : ext = true → Permits ctx root)
    (site : Site ctx root x) (yes : blockTest ext x = true)
    (ih : Children ctx root allow (blockLists x)) (path : List Nat) (tail : Bool) :
    ∃ p ns, Code ctx true x path tail p ns ∧ (allow = false → p.freeContinue = false) := by
  unfold blockTest at yes
  split at yes
  · rename_i span env a b
    refine ⟨result (legacy ctx.realm ctx.cfg) [],lex [],⟨
      Blocks.licensedBlock (blockApproval granted (.inl rfl) site.here yes) StatementAudit.Blocks.Normal.empty (l := (Node.terminal a).text)
        (u := (Node.terminal b).text)
        (ls := [.word (Node.terminal a).text,.word (Node.terminal b).text]) rfl (.inl ⟨rfl,rfl⟩),
      rfl,⟨_,rfl,rfl⟩,rfl,by simp⟩,fun _ => rfl⟩
  · rename_i span env a t e ys b
    let list := Node.production .StatementList t e ys
    have here := down site (by decide) (.tail _ (.head _))
    obtain ⟨ps,h,ct⟩ := ih _ (.head _) here.here here.valid (1::path) tail
    have names : Normal (.production .Block span env [.terminal a,list,.terminal b]) ps := by
      obtain ⟨sc,eq,l,v⟩ := h.normal
      refine ⟨.same sc.normal,?_,l,v⟩
      change (do return Scopes.same (← scopes list).normal : Declarations.Result) = _
      unfold list; rw [eq];rfl
    have parts : pieces ctx.realm ctx.opts .Block [.terminal a,list,.terminal b] path ctx.cfg tail =
        .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
      have run := h.run
      unfold compile at run
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
        show 0+1 = (1:Nat) from rfl,show Tail.child .Block [.terminal a,list,.terminal b] 1 = true from rfl,
        Bool.and_true,Bool.true_and,list,run]
      rfl
    refine ⟨_,_,⟨Blocks.licensedBlock (blockApproval granted (.inl rfl) site.here yes) names parts (.inr rfl),?_,?_⟩,ct⟩
    · obtain ⟨_,eq,l,_⟩ := names
      unfold lexicallyDeclaredNames; rw [eq]; exact l
    · obtain ⟨_,eq,_,v⟩ := names
      exact ⟨⟨_,eq,v⟩,by simp only [blockVars,result,List.filter_filter,Bool.and_self],
        by simp⟩
  · contradiction

private theorem bare_parts {ns : List JSString}
    (kind : k = .Catch ∨ k = .Finally) (word : spelling kw = w)
    (done : compile r opts x (1::path) cfg tail = .ok (.block p ns)) :
    pieces r opts k [.terminal kw,x] path cfg tail = .ok [.word w,.block p ns] := by
  have last : Tail.child k [.terminal kw,x] 1 = true := by rcases kind with rfl|rfl <;> rfl
  unfold compile at done
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
    List.mapM_nil,Nat.reduceAdd,last,Bool.and_true,Bool.true_and,done,terminal,word]
  rcases kind with rfl|rfl <;> rfl

private theorem catch_parts {ns : List JSString} {param : TryAudit.Parameter}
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

theorem armFinally (granted : ext = true → Permits ctx root)
    (site : Site ctx root (.production .Finally ts ρ xs))
    (yes : finallyTest ext (.production .Finally ts ρ xs) = true)
    (ih : Children ctx root allow (armLists (.production .Finally ts ρ xs)))
    (path : List Nat) (tail : Bool) :
    ∃ p, compile ctx.realm ctx.opts (.production .Finally ts ρ xs) path ctx.cfg tail = .ok (.cleanup p) ∧
      Facts true (.production .Finally ts ρ xs) p ∧ (allow = false → p.freeContinue = false) := by
  obtain ⟨row,m,h⟩ := projected site.input.generated (by decide)
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  cases h with | word w next =>
  cases next with | call _ z =>
  cases z
  obtain ⟨p,ns,body,ct⟩ := armBlock granted (down site (by decide) (.tail _ (.head _))) yes ih (1::path) tail
  exact ⟨_,TryAudit.compile_finally (locals := ns) (bare_parts (.inr rfl) w body.run),body.facts.wrap rfl,ct⟩

private theorem permitted {flag legacy : Bool} (weaken : flag = true → legacy = true) {pt bt : Stream} {π β : Env} {param : TryAudit.Parameter}
    {locals vars : List JSString}
    (checked : StatementErrors.checkCatch flag (.production .Catch ts ρ
      [.terminal kw,.terminal lp,.production .CatchParameter pt π xs,.terminal rp,
        .production .Block bt β ys]) = .ok ())
    (bound : boundNames (.production .CatchParameter pt π xs) = .ok param.binding.names)
    (form : (StatementErrors.direct (.production .CatchParameter pt π xs)
      .BindingIdentifier).isSome = param.simple)
    (lex : lexicallyDeclaredNames (.production .Block bt β ys) = .ok locals)
    (var : varDeclaredNames (.production .Block bt β ys) = .ok vars) :
    TryAudit.allowed legacy param.simple param.binding.names locals vars := by
  have eq := TryAudit.early (ts := ts) (ρ := ρ) (kw := .terminal kw)
      (lp := .terminal lp) (rp := .terminal rp) flag bound lex var
  rw [form] at eq
  unfold TryAudit.catchNode at eq
  rw [checked] at eq
  split at eq <;> try contradiction
  rename_i ok
  refine ⟨ok.1,ok.2.1,ok.2.2.imp_left ?_⟩
  intro h
  obtain ⟨on,form⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨weaken on,form⟩


private theorem admitted {pt : Stream} {π : Env}
    (licensed : ext = true → Exceptions.Annex.Checked ctx root)
    (site : Within root (.production .Catch ts ρ [.terminal kw,.terminal lp,
      .production .CatchParameter pt π xs,.terminal rp,y]))
    (yes : acceptedCatch ext (.production .Catch ts ρ [.terminal kw,.terminal lp,
      .production .CatchParameter pt π xs,.terminal rp,y]) = true) :
    blockTest ext y = true ∧ ∃ flag : Bool,
      (flag = true → (ctx.realm.browser || ctx.opts.legacyCatchVar) = true) ∧
      StatementErrors.checkCatch flag (.production .Catch ts ρ [.terminal kw,.terminal lp,
        .production .CatchParameter pt π xs,.terminal rp,y]) = .ok () := by
  rcases Bool.or_eq_true_iff.mp yes with common|special
  · simp only [catchTest,Bool.and_eq_true_iff] at common
    refine ⟨common.1,false,by simp,?_⟩
    have ok := common.2
    split at ok <;> first | contradiction | assumption
  · obtain ⟨on,check⟩ := Bool.and_eq_true_iff.mp special
    refine ⟨?_,_,id,licensed on site⟩
    unfold Exceptions.Annex.simple at check
    split at check
    · rename_i equality
      cases equality
      exact (Bool.and_eq_true_iff.mp check).1
    · contradiction

theorem armCatch (granted : ext = true → Permits ctx root)
    (licensed : ext = true → Exceptions.Annex.Checked ctx root)
    (site : Site ctx root (.production .Catch ts ρ xs))
    (yes : acceptedCatch ext (.production .Catch ts ρ xs) = true)
    (ih : Children ctx root allow (armLists (.production .Catch ts ρ xs)))
    (path : List Nat) (tail : Bool) :
    ∃ p param, compile ctx.realm ctx.opts (.production .Catch ts ρ xs) path ctx.cfg tail =
      .ok (.handler p param) ∧ Facts true (.production .Catch ts ρ xs) p ∧ (allow = false → p.freeContinue = false) := by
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
    obtain ⟨block,_,weaken,passed⟩ := admitted licensed site.here yes
    obtain ⟨p,locals,body,ct⟩ := armBlock granted
      (down site (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) block ih (4::path) tail
    have allowed := permitted (param := param) weaken passed bound form body.names body.facts.names
    refine ⟨p,some param.binding,?_,body.facts.wrap rfl,ct⟩
    exact (TryAudit.catch_checked (p := param) bound form body.names body.facts.names
      (catch_parts word left right bind body.run)).trans (ite_eq_left allowed)
  · cases h with | word word next =>
    cases next with | call _ z =>
    cases z
    simp only [acceptedCatch,Exceptions.Annex.simple,Bool.and_false,Bool.false_and,Bool.or_false,catchTest,
      Bool.and_eq_true_iff] at yes
    have test := yes.1
    obtain ⟨p,ns,body,ct⟩ := armBlock granted (down site (by decide) (.tail _ (.head _))) test ih (1::path) tail
    exact ⟨_,none,TryAudit.compile_bare (locals := ns) rfl (bare_parts (.inl rfl) word body.run),
      body.facts.wrap rfl,ct⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
