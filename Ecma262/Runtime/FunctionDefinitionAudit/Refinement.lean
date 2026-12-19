module

public import Ecma262.Runtime.FunctionDefinitionAudit.Grammar
public import Ecma262.Runtime.ParameterAudit.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ASI
open ParameterAudit (Frame Layout)

private inductive Restored (c : Config) : List Node → List Node → Prop
  | nil : Restored c [] []
  | cons (change : Refines c x y) (mask : List Bool) (rest : Restored c xs ys) :
      Restored c (x::xs) (restoreSpans mask y :: ys)

variable {c : Config} {k : Kind} {tree : Node} {xs ys : List Node} {d : Definition k}

private theorem restore_forest (change : RefinesChildren c xs ys) (mask : List Bool) (rev : List Node) :
    ∃ zs, ((ys.zip (ys.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ zs ∧ Restored c xs zs := by
  induction xs generalizing ys mask rev with
  | nil => cases change; exact ⟨[],(List.append_nil _).symm,.nil⟩
  | cons x xs ih =>
    cases change with | @cons _ y _ _ head more =>
    obtain ⟨zs,eq,rest⟩ := ih more (mask.drop y.span.length) (restoreSpans mask y :: rev)
    exact ⟨_,by simpa using eq,.cons head mask rest⟩

private theorem restored (change : Refines c d.node tree) (mask : List Bool) :
    ∃ ys, restoreSpans mask tree = .production k.goal (written mask d.span) d.env ys ∧
      Restored c d.children ys := by
  have same : ∃ ys, tree = .production k.goal d.span d.env ys ∧
      RefinesChildren c d.children ys := by
    unfold Definition.node at change
    generalize d.children = ns at change ⊢
    cases k <;> cases change with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ use => simp [Supplemental.assignmentContext,Kind.goal] at use
  obtain ⟨ys,rfl,below⟩ := same
  obtain ⟨zs,eq,witness⟩ := restore_forest below mask []
  refine ⟨zs,?_,witness⟩
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production k.goal (written mask d.span) d.env) eq

private theorem terminal (change : Restored c (.terminal ts :: xs) ys) :
    ∃ zs, ys = .terminal ts :: zs ∧ Restored c xs zs := by
  cases change with
  | cons step _ rest => cases step; exact ⟨_,rfl,rest⟩

private theorem child {f : Frame} (change : Restored c (f.node nt :: xs) ys) :
    ∃ (g : Frame) (zs : List Node), ys = g.node nt :: zs ∧ g.env = f.env ∧ Restored c xs zs := by
  cases change with
  | cons step mask rest =>
    cases f
    unfold Frame.node at step
    cases step <;> exact ⟨⟨_,_,_⟩,_,rfl,rfl,rest⟩

private theorem parameters {f : Frame} (layout : Layout .FormalParameters f)
    (change : Restored c (f.node .FormalParameters :: xs) ys) :
    ∃ (g : Frame) (zs : List Node), ys = g.node .FormalParameters :: zs ∧ g.env = f.env ∧
      Layout .FormalParameters g ∧ Restored c xs zs := by
  obtain ⟨g,_,rfl,eq,rest⟩ := child change
  refine ⟨g,_,rfl,eq,?_,rest⟩
  generalize h : g.node .FormalParameters :: _ = zs at change
  cases change with
  | cons step mask _ =>
    obtain ⟨_,e,shape⟩ := layout.restore step mask
    have same := (List.cons.inj h).1.trans e
    simp only [Frame.node,Node.production.injEq] at same
    obtain ⟨_,span,env,children⟩ := same
    cases g
    simp only at span env children
    subst_vars
    exact shape

private theorem leading (change : Restored c d.children ys) :
    ∃ (id : Option Frame) (zs : List Node), ys = (if k.async then [.terminal d.start] else []) ++
        [.terminal [d.keyword]] ++ (id.toList.map fun f => f.node .BindingIdentifier) ++ zs ∧
      (id = none → d.id = none) ∧
      Restored c [.terminal [d.left],d.params,.terminal [d.right],.terminal [d.openBrace],
        d.body,.terminal [d.closeBrace]] zs := by
  unfold Definition.children at change
  cases a : k.async <;> cases b : d.id
  all_goals
    simp only [a,b,Bool.false_eq_true,ite_false,ite_true,Option.toList,
      List.map_nil,List.map_cons,List.nil_append,List.cons_append] at change ⊢
    obtain ⟨_,rfl,next⟩ := terminal change
  · exact ⟨none,_,rfl,fun _ => trivial,next⟩
  · obtain ⟨id,_,rfl,_,rest⟩ := child next
    exact ⟨some id,_,rfl,by simp,rest⟩
  · obtain ⟨_,rfl,rest⟩ := terminal next
    exact ⟨none,_,rfl,fun _ => trivial,rest⟩
  · obtain ⟨_,rfl,rest⟩ := terminal next
    obtain ⟨id,_,rfl,_,tail⟩ := child rest
    exact ⟨some id,_,rfl,by simp,tail⟩

theorem Valid.restore (valid : Valid d) (change : Refines c d.node tree) (mask : List Bool) :
    Form k (restoreSpans mask tree) := by
  obtain ⟨_,eq,below⟩ := restored change mask
  obtain ⟨id,_,rfl,missing,rest⟩ := leading below
  obtain ⟨_,rfl,s1⟩ := terminal rest
  obtain ⟨formals,_,rfl,env,layout,s2⟩ := parameters valid.formals s1
  obtain ⟨_,rfl,s3⟩ := terminal s2
  obtain ⟨_,rfl,s4⟩ := terminal s3
  obtain ⟨body,_,rfl,_,s5⟩ := child s4
  obtain ⟨_,rfl,s6⟩ := terminal s5
  cases s6
  exact ⟨{d with span := written mask d.span, id, formals, code := body},eq,layout,
    fun decl absent => valid.defaultOnly decl (missing absent),valid.line,
    by change formals.env _ = _; rw [env,valid.yieldOff],
    by change formals.env _ = _; rw [env,valid.await]⟩

theorem fromText (parsed : RefinedText c k.goal args src tree) : Form k tree := by
  cases parsed with
  | parsed _ parse _ refined =>
    obtain ⟨d,eq,valid⟩ := generated k parse
    have step := refined.refines
    rw [eq] at step
    exact valid.restore step _

end Ecma262.Runtime.FunctionDefinitionAudit
