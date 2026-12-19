module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Arms
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Commands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ext : Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

open Exceptions (down pair_parts triple_parts pair triple lists)
open StatementAudit.Exceptions (projected)
open TryAudit (Arms)

private theorem shape (yes : attempt ext x = true) :
    ∃ ts ρ us σ xs, x = .production .Statement ts ρ [.production .TryStatement us σ xs] := by
  unfold attempt at yes
  split at yes <;> first | contradiction | exact ⟨_,_,_,_,_,rfl⟩

theorem guarded (granted : ext = true → Permits ctx root)
    (licensed : ext = true → Exceptions.Annex.Checked ctx root)
    (s : ParameterOperands.Supply ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : attempt ext x = true)
    (ih : Children ctx root allow (lists x)) (path : List Nat) (tail : Bool) :
    Switch.Part ctx allow x path tail := by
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
    simp only [attempt,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first,ct⟩ := armBlock granted (down here (by decide) (.tail _ (.head _))) yes.1
      (fun _ m => ih _ (List.mem_append_left _ m)) (1::0::path) false
    obtain ⟨q,param,done,facts,ht⟩ := armCatch granted licensed (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (2::0::path) tail
    refine ⟨Arms.program (.caught q param) p,Jumps.wrap (TryAudit.compile_try (arm := .caught q param)
      (s := p) (locals := locals) (pair_parts kw first.run done)),pair first.facts facts rfl _,?_⟩
    intro no
    simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,ct no,ht no]
  · cases rest
    simp only [attempt,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first,ct⟩ := armBlock granted (down here (by decide) (.tail _ (.head _))) yes.1
      (fun _ m => ih _ (List.mem_append_left _ m)) (1::0::path) false
    obtain ⟨q,done,facts,ft⟩ := armFinally granted (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (2::0::path) tail
    refine ⟨Arms.program (.cleanup q) p,Jumps.wrap (TryAudit.compile_try (arm := .cleanup q)
      (s := p) (locals := locals) (pair_parts kw first.run done)),pair first.facts facts rfl _,?_⟩
    intro no
    simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,ct no,ft no]
  · cases rest with | call _ z =>
    cases z
    simp only [attempt,Bool.and_eq_true_iff] at yes
    simp only [lists] at ih
    obtain ⟨p,locals,first,ct⟩ := armBlock granted (down here (by decide) (.tail _ (.head _))) yes.1.1
      (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_left _ m))) (1::0::path) false
    obtain ⟨q,param,caught,cfacts,ht⟩ := armCatch granted licensed (down here (by decide) (.tail _ (.tail _ (.head _)))) yes.1.2
      (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_right _ m))) (2::0::path) false
    obtain ⟨f,done,facts,ft⟩ := armFinally granted (down here (by decide) (.tail _ (.tail _ (.tail _ (.head _))))) yes.2
      (fun _ m => ih _ (List.mem_append_right _ m)) (3::0::path) tail
    refine ⟨Arms.program (.both q param f) p,Jumps.wrap (TryAudit.compile_try
      (triple_parts kw first.run caught done)),triple first.facts cfacts facts rfl _,?_⟩
    intro no
    simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,ct no,ht no,ft no]

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
