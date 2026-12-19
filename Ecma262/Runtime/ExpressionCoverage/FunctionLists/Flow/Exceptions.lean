module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Assemble

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
open Grammar ScriptSyntax LoopAudit
open TryAudit (Arms)
open StatementAudit.Exceptions (projected)

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

variable {ctx : Context} {root x : Node} {allow : Bool} {path : List Nat} {tail : Bool}

/-- The protected block cannot inherit tail position. The catch block
inherits it only in the absence of finally. The last arm always inherits
the incoming flag, with child paths counted including every terminal. -/
structure Installed (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool)
    (body : ScriptBody) (arms : Arms) : Prop where
  valid : arms.valid
  compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body (arms.program body))
  names : Exports allow x (arms.program body)

theorem Installed.runs {body : ScriptBody} {arms : Arms}
    (cert : Installed ctx allow x path tail body arms) (δ : Dispatch) :
    ReferenceRecords.run δ ((arms.program body).run ctx.realm) = arms.effect δ ctx.realm body :=
  TryAudit.run_program cert.valid

private theorem shape (yes : testWith dup x = true) :
    ∃ ts ρ us σ xs, x = .production .Statement ts ρ [.production .TryStatement us σ xs] := by
  unfold testWith at yes
  split at yes <;> first | contradiction | exact ⟨_,_,_,_,_,rfl⟩

theorem installed (granted : dup = true → Permits ctx root)
    (s : ParameterOperands.Supply ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : testWith dup x = true)
    (ih : Children ctx root allow (lists x)) (path : List Nat) (tail : Bool) :
    ∃ body arms, Installed ctx allow x path tail body arms := by
  have site : StaticSeries.Site ctx root x := ⟨s,pos,v⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := shape yes
  have here := down site (by decide) (.head _)
  obtain ⟨row,m,h⟩ := projected here.input.generated (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    cases h
    rename_i kw t
    cases t
    rename_i body t
    cases t
    rename_i second rest
  · cases rest
    simp only [testWith,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first⟩ := block granted (down here (by decide) (.tail _ (.head _))) yes.1
      (fun _ m => ih _ (List.mem_append_left _ m)) (1::0::path) false
    obtain ⟨q,param,done,facts,ok⟩ := handler granted (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (2::0::path) tail
    exact ⟨p,.caught q param,ok,Jumps.wrap (TryAudit.compile_try (arm := .caught q param)
      (s := p) (locals := locals) (pair_parts kw first.run done)),pair first.facts facts rfl _⟩
  · cases rest
    simp only [testWith,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first⟩ := block granted (down here (by decide) (.tail _ (.head _))) yes.1
      (fun _ m => ih _ (List.mem_append_left _ m)) (1::0::path) false
    obtain ⟨q,done,facts⟩ := finalizer granted (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (2::0::path) tail
    exact ⟨p,.cleanup q,trivial,Jumps.wrap (TryAudit.compile_try (arm := .cleanup q)
      (s := p) (locals := locals) (pair_parts kw first.run done)),pair first.facts facts rfl _⟩
  · cases rest with | call _ z =>
    cases z
    simp only [testWith,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first⟩ := block granted (down here (by decide) (.tail _ (.head _))) yes.1.1
      (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_left _ m))) (1::0::path) false
    obtain ⟨q,param,caught,cfacts,ok⟩ := handler granted (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.1.2
      (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_right _ m))) (2::0::path) false
    obtain ⟨f,done,facts⟩ := finalizer granted (down here (by decide) (.tail _ (.tail _ (.tail _ (.head _))))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (3::0::path) tail
    exact ⟨p,.both q param f,ok,Jumps.wrap (TryAudit.compile_try
      (triple_parts kw first.run caught done)),triple first.facts cfacts facts rfl _⟩

theorem branch (granted : dup = true → Permits ctx root)
    (s : ParameterOperands.Supply ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : testWith dup x = true)
    (ih : ∀ y ∈ lists x, Within root y → Valid ctx y → ∀ path tail,
      ∃ ps, Blocks.Rows ctx y path tail ps allow)
    (path : List Nat) (tail : Bool) : Branch ctx allow x path tail := by
  obtain ⟨_,_,cert⟩ := installed granted s pos v yes ih path tail
  exact ⟨_,cert.compiled,cert.names⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
