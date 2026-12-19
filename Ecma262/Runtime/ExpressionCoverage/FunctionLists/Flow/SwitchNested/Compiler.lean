module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Conditional
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Named
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Permits
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.WithBody
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Scope
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Try
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ext : Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

open Jumps (child_valid)
open StatementAudit.Blocks (result legacy)
variable {a b : Grammar.Stream}

def Element (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p, Blocks.Element ctx x path tail p true ∧ (allow = false → p.freeContinue = false)

def Output (ctx : Context) (allow : Bool) (x : Node) (path : List Nat) (tail : Bool) :=
  match x.symbol with
  | some .StatementList => Rows ctx allow x path tail
  | some .StatementListItem => Element ctx allow x path tail
  | some .Statement => Switch.Part ctx allow x path tail
  | _ => False

private theorem unitCode (h : Switch.Part ctx allow (.production .Statement us σ xs) (0::path) tail) :
    Element ctx allow (.production .StatementListItem ts ρ [.production .Statement us σ xs]) path tail := by
  obtain ⟨p,run,exp,ct⟩ := h
  obtain ⟨q,ok⟩ := toElement (ts := ts) (ρ := ρ) (ctx := ctx) (allow := true) ⟨p,run,exp⟩
  have same := ok.run
  rw [StatementAudit.compile_wrapper (by decide)] at same
  cases same.symm.trans run
  exact ⟨_,ok,ct⟩

private theorem scope (h : Blocks.Rows ctx (.production .StatementList t e ys) (1::0::0::path) tail ps true)
    (ct : allow = false → (ScriptBody.list ps).freeContinue = false)
    (yes : Blocks.Authorized ctx.realm ctx.cfg (.production .Block ws υ [.terminal a,.production .StatementList t e ys,.terminal b])) :
    Switch.Part ctx allow (.production .Statement us σ [.production .BlockStatement vs τ [.production .Block ws υ
      [.terminal a,.production .StatementList t e ys,.terminal b]]]) path tail := by
  let list := Node.production .StatementList t e ys
  have names : Normal (.production .Block ws υ [.terminal a,list,.terminal b]) ps := by
    obtain ⟨sc,eq,l,v⟩ := h.normal
    refine ⟨.same sc.normal,?_,l,v⟩
    change (do return Scopes.same (← scopes list).normal : Declarations.Result) = _
    unfold list; rw [eq]; rfl
  have parts : pieces ctx.realm ctx.opts .Block [.terminal a,list,.terminal b] (0::0::path) ctx.cfg tail =
      .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
    have run := h.run
    unfold compile at run
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      show 0+1 = (1:Nat) from rfl,show Tail.child .Block [.terminal a,list,.terminal b] 1 = true from rfl,
      Bool.and_true,Bool.true_and,list,run]
    rfl
  exact ⟨_,Jumps.wrap (Blocks.enclose (Blocks.licensedBlock yes names parts (.inr rfl))),
    Exports.block names h.closed,ct⟩

private theorem child (v : Valid ctx (.production k ts ρ xs))
    (tag : k ∈ [.StatementList,.StatementListItem,.Statement,.BlockStatement,.Block,.LabelledStatement,.LabelledItem])
    (mem : .production j us σ ys ∈ xs) : Valid ctx (.production j us σ ys) := by
  refine v.child mem ?_
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl


theorem compiled {x : Node} (s : ParameterOperands.Supply ctx root)
    (checked : StaticSeries.Checked root) (added : Offered ctx root offer) (fn : Web.Functions ctx root offer) (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x)
    (h : All (Switch.Child ctx root allow) (expand offer ext x)) (path : List Nat) (tail : Bool) :
    Output ctx allow x path tail := by
  rw [expand.eq_def] at h
  split at h <;> subst_vars
  · obtain ⟨p,run,ct⟩ := compiled s checked added fn permitted (pos.child (.head _)).position (child v (by decide) (.head _))
      h (0::path) (Tail.child .StatementList _ 0 && tail)
    refine ⟨_,Blocks.one run,?_⟩
    intro no
    simp [ScriptBody.list,ct no]
  · obtain ⟨ps,left,ct⟩ := compiled s checked added fn permitted (pos.child (.head _)).position (child v (by decide) (.head _))
      h.pair.1 (0::path) (Tail.child .StatementList _ 0 && tail)
    obtain ⟨p,right,rt⟩ := compiled s checked added fn permitted (pos.child (.tail _ (.head _))).position
      (child v (by decide) (.tail _ (.head _))) h.pair.2 (1::path) (Tail.child .StatementList _ 1 && tail)
    refine ⟨_,Blocks.more left right,?_⟩
    intro no
    have clear := ct no
    change ps.any ScriptBody.freeContinue = false at clear
    change (ps ++ [p]).any ScriptBody.freeContinue = false
    rw [List.any_append,clear]
    simp [rt no]
  · split at h
    · rename_i extra
      obtain ⟨p,d,_⟩ := added _ pos v rfl extra path tail
      exact ⟨p,⟨d.run,d.normal,d.top,fun _ => d.brk rfl,fun _ => d.cont rfl⟩,fun _ => d.cont rfl⟩
    exact unitCode (compiled s checked added fn permitted (pos.child (.head _)).position (child v (by decide) (.head _))
      h (0::path) tail)
  · rcases Bool.or_eq_true_iff.mp h.check with ordinary|extra
    case inr =>
      obtain ⟨p,d,_⟩ := added _ pos v rfl extra path tail
      exact ⟨p,⟨d.run,d.normal,d.top,fun _ => d.brk rfl,fun _ => d.cont rfl⟩,fun _ => d.cont rfl⟩
    obtain ⟨p,d⟩ := Blocks.leaf s checked pos v
      (Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr ordinary)))) path tail
    exact ⟨p,⟨d.run,d.normal,d.top,fun _ => d.brk rfl,fun _ => d.cont rfl⟩,fun _ => d.cont rfl⟩
  · exact Switch.fromBranch (empty ctx path tail)
  · have a := (pos.child (.head _)).position
    have b := (a.child (.head _)).position
    have va := child v (by decide) (.head _)
    have vb := child va (by decide) (.head _)
    obtain ⟨_,r,ct⟩ := compiled s checked added fn permitted (b.child (.tail _ (.head _))).position
      (child vb (by decide) (.tail _ (.head _))) h.pair.2 (1::0::0::path) tail
    exact scope r ct (blockApproval permitted (.inl rfl) b h.pair.1.check)
  · have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc,ct⟩ := compiled s checked added fn permitted (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      h (4::0::path) tail
    exact ⟨_,Jumps.wrap (Iteration.single (plain h) test left),lc.single rfl _,ct⟩
  · obtain ⟨yes,no⟩ := h.pair
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc,ct⟩ := compiled s checked added fn permitted (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      yes (4::0::path) tail
    obtain ⟨_,right,rc,rt⟩ := compiled s checked added fn permitted
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      no (6::0::path) tail
    refine ⟨_,Jumps.wrap (Iteration.double (plain yes) (plain no) test left right),lc.double rc rfl _,?_⟩
    intro off
    simp [ScriptBody.nested,ScriptBody.list,ct off,rt off]
  · obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp h.check
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) first legal
    exact Switch.fromBranch (Web.single ok rfl test (l _ (4::0::path) tail))
  · obtain ⟨both,second⟩ := h.pair
    obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp both.check
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) first legal
    have r := armStatement (compiled s checked added fn permitted (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) second (6::0::path) tail)
    exact conditional ok rfl test (armFunction (l false (4::0::path) tail)) r
  · obtain ⟨both,second⟩ := h.pair
    obtain ⟨on,first⟩ := Bool.and_eq_true_iff.mp both.check
    have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨legal,ok⟩ := (permitted on).conditional here rfl
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (child_valid seen (by decide) (.tail _ (.tail _ (.head _)))) (2::0::path) false
    have l := armStatement (compiled s checked added fn permitted (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) second (4::0::path) tail)
    have r := fn (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).position
      (child_valid seen (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) first legal
    exact conditional ok rfl test l (armFunction (r false (6::0::path) tail))
  · obtain ⟨both,second⟩ := Bool.and_eq_true_iff.mp h.check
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
    exact Switch.fromBranch (Web.double ok rfl test (l _ (4::0::path) tail) (r _ (6::0::path) tail))
  · split at h
    · rename_i yes
      apply guarded permitted (fun on => (permitted on).catches) s pos v yes _ path tail
      intro y mem loc ok i t
      have proof := compiled s checked added fn permitted loc ok (h.each mem) i t
      unfold Output at proof
      rw [Exceptions.tag mem] at proof
      exact proof
    · exact Switch.fromBranch (h.given pos v path tail)
  · have here := (pos.child (.head _)).position
    have seen := child_valid v (by decide) (.head _)
    obtain ⟨_,test⟩ := Jumps.expression s (here.child (.tail _ (.tail _ (.head _))))
      (WithBody.valid seen (.tail _ (.tail _ (.head _)))) (2::0::path) false
    obtain ⟨_,left,lc,ct⟩ := compiled s checked added fn permitted
      (here.child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position
      (WithBody.valid seen (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) h.pair.2 (4::0::path) tail
    exact ⟨_,Jumps.wrap (WithBody.compiled ((permitted h.pair.1.check).withBody here) test left),
      lc.single rfl _,ct⟩
  · have scope := child v (by decide) (.head _)
    have item := child scope (by decide) (.tail _ (.tail _ (.head _)))
    have mark := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.pair.1.check).1).2
    exact Named.labelWith (P := fun flag => allow = false → flag = false) (allow := true) s
      (child scope (by decide) (.head _)) (eq_of_beq mark)
      (compiled s checked added fn permitted (pos.trans ⟨[0,2,0],rfl⟩)
        (child item (by decide) (.head _)) h.pair.2 (0::2::0::path) tail)
  · exact ⟨_,Jumps.stop_code,⟨⟨[],rfl,rfl⟩,rfl,rfl,rfl,rfl,by simp⟩,fun _ => rfl⟩
  · exact Switch.fromBranch (h.given pos v path tail)
  · cases h.check
termination_by sizeOf x
decreasing_by
  all_goals subst_vars; first | exact (Exceptions.below mem).smaller | simp; omega

theorem branch (s : ParameterOperands.Supply ctx root) (checked : StaticSeries.Checked root) (added : Offered ctx root offer) (fn : Web.Functions ctx root offer)
    (permitted : ext = true → Permits ctx root)
    (pos : Within root x) (v : Valid ctx x) (yes : test offer ext x = true)
    (ih : ∀ y ∈ branches offer ext x, Within root y → Valid ctx y → ∀ path tail, Branch ctx allow y path tail)
    (path : List Nat) (tail : Bool) : Branch ctx allow x path tail := by
  refine Switch.branchInner s checked added permitted pos v (Bool.and_eq_true_iff.mp yes).1 ?_ path tail
  intro y mem loc ok i t
  have proof := compiled s checked added fn permitted loc ok (All.start (P := Switch.Child ctx root allow) yes ih mem) i t
  unfold Output at proof
  rw [Switch.tag mem] at proof
  exact proof

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
