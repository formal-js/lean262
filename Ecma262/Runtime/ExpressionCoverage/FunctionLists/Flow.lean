module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Web.Conditional
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Named
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Compiler
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Permits
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.WithBody
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Tree
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Scope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}

open Jumps (child_valid expression wrap loop)

def Output (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) : Prop :=
  match x.symbol with
  | some .StatementList => ∃ ps, Blocks.Rows ctx x path tail ps allow
  | some .StatementListItem => ∃ p, Blocks.Element ctx x path tail p allow
  | some .Statement => Branch ctx allow x path tail
  | _ => False

private theorem child (v : Valid ctx (.production k ts ρ xs))
    (tag : k ∈ [.StatementList,.StatementListItem,.Statement,.BlockStatement,.Block,.LabelledStatement,.LabelledItem,.BreakStatement,.ContinueStatement])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine v.child mem ?_
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl

/-- Preserve both name projections and all compiler paths, including
the loop test after the body in a do-while statement. -/
theorem compileUsing {offer : Node → Bool} (added : Offered ctx root offer)
    (fn : Web.Functions ctx root offer) (extra : ForInOf.Annex.Extra ctx root offer)
    {ext : Bool} (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : treeUsing offer ext allow x = true)
    (path : List Nat) (tail : Bool) : Output ctx allow x path tail := by
  fun_induction treeUsing offer ext allow x generalizing path tail
  · rename_i ih
    obtain ⟨_,e⟩ := ih (pos.child (.head _)).position (child v (by decide) (.head _)) yes (0::path)
      (Tail.child .StatementList _ 0 && tail)
    exact ⟨_,Blocks.one e⟩
  · rename_i ih jh
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,l⟩ := ih (pos.child (.head _)).position (child v (by decide) (.head _)) left
      (0::path) (Tail.child .StatementList _ 0 && tail)
    obtain ⟨_,r⟩ := jh (pos.child (.tail _ (.head _))).position (child v (by decide) (.tail _ (.head _)))
      right (1::path) (Tail.child .StatementList _ 1 && tail)
    exact ⟨_,Blocks.more l r⟩
  · rename_i ih
    rcases Bool.or_eq_true_iff.mp yes with yes|more
    case inr =>
      obtain ⟨p,h,_⟩ := added _ pos v rfl more path tail
      exact ⟨p,h.run,h.normal,h.top,fun _ => h.brk rfl,fun _ => h.cont rfl⟩
    exact toElement (ih (pos.child (.head _)).position (child v (by decide) (.head _)) yes (0::path) tail)
  · rcases Bool.or_eq_true_iff.mp yes with yes|more
    case inr =>
      obtain ⟨p,h,_⟩ := added _ pos v rfl more path tail
      exact ⟨p,h.run,h.normal,h.top,fun _ => h.brk rfl,fun _ => h.cont rfl⟩
    obtain ⟨p,h⟩ := Blocks.leaf s checked pos v
      (Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr yes)))) path tail
    exact ⟨p,h.run,h.normal,h.top,fun _ => h.brk rfl,fun _ => h.cont rfl⟩
  · exact empty ctx path tail
  · rename_i ih
    obtain ⟨names,body⟩ := Bool.and_eq_true_iff.mp yes
    have a := (pos.child (.head _)).position
    have b := (a.child (.head _)).position
    have va := child v (by decide) (.head _)
    have vb := child va (by decide) (.head _)
    obtain ⟨_,r⟩ := ih (b.child (.tail _ (.head _))).position
      (child vb (by decide) (.tail _ (.head _))) body (1::0::0::path) tail
    exact full r (blockApproval permitted (.inl rfl) b names)
  · exact var s pos v path tail
  · rename_i ih
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) yes (4::0::path) tail
    exact ⟨_,Jumps.wrap (Iteration.single (notLabelled yes) test left),lc.single rfl _⟩
  · rename_i ih jh
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) a (4::0::path) tail
    obtain ⟨_,right,rc⟩ := jh
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) b (6::0::path) tail
    exact ⟨_,Jumps.wrap (Iteration.double (notLabelled a) (notLabelled b) test left right),lc.double rc rfl _⟩
  · obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp yes
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) first legal
    exact Web.single ok rfl test (l _ (4::0::path) tail)
  · rename_i ih
    obtain ⟨both,second⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp both
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) first legal
    have r := Web.ordinary (ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) second (6::0::path) tail)
    exact Web.double ok rfl test (l _ (4::0::path) tail) r
  · rename_i ih
    obtain ⟨both,second⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp both
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := Web.ordinary (ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) second (4::0::path) tail)
    have r := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) first legal
    exact Web.double ok rfl test l (r _ (6::0::path) tail)
  · obtain ⟨both,second⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp both
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) first legal
    have r := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) second legal
    exact Web.double ok rfl test (l _ (4::0::path) tail) (r _ (6::0::path) tail)
  · rename_i ih
    have here := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := child_valid (child_valid (child_valid v (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) yes (4::0::0::0::path) tail
    exact ⟨_,Jumps.loop (Iteration.pre (notLabelled yes) test code),good.loop rfl _⟩
  · rename_i ih
    have here := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
    have seen := child_valid (child_valid (child_valid v (by decide) (.head _)) (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (4::0::0::0::path) false
    obtain ⟨_,code,good⟩ := ih (here.child (.tail _ (.head _))).position
      (child_valid seen (by decide) (.tail _ (.head _))) yes (1::0::0::0::path) tail
    exact ⟨_,Jumps.loop (Iteration.post (notLabelled yes) test code),good.loop rfl _⟩
  · rename_i ih
    obtain ⟨pass,children⟩ := Bool.and_eq_true_iff.mp yes
    refine Classic.compiled s checked pos v pass path tail ?_
    intro t e cs mem path'  site valid
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    exact ih ⟨_,mem⟩ site valid hit path' tail
  · rename_i loopTs loopEnv cs ih
    obtain ⟨pass,children⟩ := Bool.and_eq_true_iff.mp yes
    by_cases legacy : (ext && ForInOf.Annex.header loopTs loopEnv cs) = true
    · obtain ⟨on,head⟩ := Bool.and_eq_true_iff.mp legacy
      have atLoop := (((pos.child (.head _)).position.child (.head _)).position.child (.head _)).position
      refine ForInOf.Annex.compiled s checked ((permitted on).initialized atLoop head)
        pos v head path tail ?_
      intro t e cs mem path' tail' site valid
      have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
      rcases Bool.or_eq_true_iff.mp hit with old|new
      · exact ForInOf.Annex.ordinary (ih ⟨_,mem⟩ site valid old path' tail')
      · exact extra site valid (Bool.and_eq_true_iff.mp new).2 path' tail'
    have standard := (Bool.or_eq_true_iff.mp pass).resolve_right legacy
    refine ForInOf.compiled s checked pos v standard path tail ?_
    intro t e cs mem path' tail' site valid
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    have ok := (Bool.or_eq_true_iff.mp hit).resolve_right (fun h => legacy (Bool.and_eq_true_iff.mp h).1)
    exact ih ⟨_,mem⟩ site valid ok path' tail'
  · rename_i ih
    obtain ⟨pass,children⟩ := Bool.and_eq_true_iff.mp yes
    cases ext
    · refine Exceptions.branch (dup := false) (by simp) s pos v pass ?_ path tail
      intro y mem site valid path' tail'
      have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
      have rows := ih ⟨_,mem⟩ site valid hit path' tail'
      obtain ⟨_,_,_,rfl⟩ := Exceptions.production mem
      exact rows
    refine Exceptions.Annex.branch (dup := true) permitted s (permitted rfl).catches pos v pass ?_ path tail
    intro y mem site valid path' tail'
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    have rows := ih ⟨_,mem⟩ site valid hit path' tail'
    obtain ⟨_,_,_,rfl⟩ := Exceptions.production mem
    exact rows
  · rename_i ih
    obtain ⟨on,body⟩ := Bool.and_eq_true_iff.mp yes
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (WithBody.valid seen (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc⟩ := ih (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (WithBody.valid seen (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) body (4::0::path) tail
    exact ⟨_,Jumps.wrap (WithBody.compiled ((permitted on).withBody here) test left),lc.single rfl _⟩
  · rename_i ih
    obtain ⟨pass,children⟩ := Bool.and_eq_true_iff.mp yes
    refine SwitchNested.branch s checked added fn permitted pos v pass ?_ path tail
    intro y mem site valid path' tail'
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    have branch := ih ⟨_,mem⟩ site valid hit path' tail'
    obtain ⟨_,_,_,rfl⟩ := SwitchNested.production mem
    exact branch
  · rename_i ih
    obtain ⟨guard,body⟩ := Bool.and_eq_true_iff.mp yes
    have scope := child v (by decide) (.head _)
    have item := child scope (by decide) (.tail _ (.tail _ (.head _)))
    exact Named.label s (child scope (by decide) (.head _))
      (eq_of_beq (Bool.and_eq_true_iff.mp guard).2)
      (ih (pos.trans ⟨[0,2,0],rfl⟩) (child item (by decide) (.head _)) body (0::2::0::path) tail)
  · have kind := (Bool.and_eq_true_iff.mp yes).2
    simp only [Bool.or_eq_true,beq_iff_eq] at kind
    rcases kind with rfl|rfl
    · exact Named.jump s (child (child v (by decide) (.head _)) (by decide) (.tail _ (.head _))) (.inl rfl)
    · exact Named.jump s (child (child v (by decide) (.head _)) (by decide) (.tail _ (.head _))) (.inr rfl)
  · exact old s pos v yes path tail
  · contradiction

theorem compileWith {ext : Bool} (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : treeWith ext allow x = true)
    (path : List Nat) (tail : Bool) : Output ctx allow x path tail := by
  exact compileUsing (offer := fun _ => false) (by intro _ _ _ _ h; contradiction)
    (by intro _ _ _ _ _ h; contradiction) (by intro _ _ _ _ _ h; contradiction) s checked permitted pos v yes path tail

theorem compile_tree (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root)
    (pos : Within root x) (v : Valid ctx x) (yes : tree allow x = true)
    (path : List Nat) (tail : Bool) : Output ctx allow x path tail := by
  exact compileWith s checked (fun impossible => by contradiction) pos v yes path tail

def family : Family where
  accepts := item
  compile s checked x pos v yes := by
    unfold item at yes
    split at yes
    · refine ⟨⟨_,_,_,rfl⟩,?_⟩
      intro path tail
      obtain ⟨_,p⟩ := compile_tree s checked pos v yes path tail
      exact p.item
    · contradiction
  closed yes := by
    unfold item at yes
    split at yes
    · exact fun q l => safe yes q l (by simp)
    · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
