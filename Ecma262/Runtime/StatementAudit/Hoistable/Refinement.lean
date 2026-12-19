module

public import Ecma262.Runtime.StatementAudit.Hoistable.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ASI ParameterAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private inductive Moved (x : Node) : Node → Prop
  | restored (step : Refines c x y) (mask : List Bool) : Moved x (restoreSpans mask y)

private inductive Kids : List Node → List Node → Prop
  | nil : Kids [] []
  | cons (head : Moved x y) (tail : Kids xs ys) : Kids (x :: xs) (y :: ys)

private def restored : List Bool → List Node → List Node
  | _, [] => []
  | mask, x :: xs => restoreSpans mask x :: restored (mask.drop x.span.length) xs

private theorem fold (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restored mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restored]
  | cons x xs ih => simp [restored,ih]

private theorem restoreNode (nt : NT) (ts : Stream) (env : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts env xs) =
      .production nt (written mask ts) env (restored mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) env) (fold xs mask [])

private theorem Kids.change (step : RefinesChildren c xs ys) (mask : List Bool) :
    Kids xs (restored mask ys) := by
  induction step using RefinesChildren.rec (motive_1 := fun _ _ _ => True) generalizing mask with
  | nil => exact .nil
  | cons h _ _ ih => exact .cons (.restored h mask) (ih _)
  | _ => trivial

private theorem Moved.production (ok : nt ∈ [NT.FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,
    .AsyncGeneratorDeclaration,.GeneratorBody,.AsyncFunctionBody,.AsyncGeneratorBody]) (h : Moved (.production nt ts ρ xs) out) :
    ∃ span ys, out = .production nt span ρ ys ∧ Kids xs ys := by
  cases h with
  | @restored c _ step mask =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      cases step with
      | unchanged => exact ⟨_,_,restoreNode _ _ _ _ _,Kids.change (Ecma262.Grammar.RefinesChildren.refl c xs) mask⟩
      | production below => exact ⟨_,_,restoreNode _ _ _ _ _,Kids.change below mask⟩
      | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem Moved.terminal (h : Moved (.terminal ts) y) : y = .terminal ts := by
  cases h with | restored step mask => cases step; rfl

private theorem Moved.leaf {f : Frame} (h : Moved (f.node nt) y) :
    ∃ g : Frame, y = g.node nt ∧ g.env = f.env := by
  cases h with
  | restored step mask =>
    rcases f with ⟨_,_,_⟩
    unfold Frame.node at step
    cases step <;> exact ⟨⟨_,_,_⟩,rfl,rfl⟩

private theorem Moved.parameters {f : Frame} (h : Moved (f.node .FormalParameters) y)
    (layout : Layout .FormalParameters f) :
    ∃ g : Frame, y = g.node .FormalParameters ∧ g.env = f.env ∧ Layout .FormalParameters g := by
  obtain ⟨g,rfl,env⟩ := h.leaf
  refine ⟨_,rfl,env,?_⟩
  generalize eq : g.node .FormalParameters = out at h
  cases h with
  | restored step mask =>
    obtain ⟨v,hv,valid⟩ := layout.restore step mask
    have same := eq.trans hv
    cases g; cases v; cases same; exact valid

private theorem Moved.wrapper {f : Frame} (tag : nt ∈ [NT.GeneratorBody,.AsyncFunctionBody,.AsyncGeneratorBody])
    (h : Moved (.production nt ts env [f.node .FunctionBody]) y) :
    ∃ span, ∃ g : Frame, y = .production nt span env [g.node .FunctionBody] ∧ g.env = f.env := by
  obtain ⟨_,_,rfl,kids⟩ := h.production (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
    rcases tag with rfl|rfl|rfl <;> decide)
  cases kids with
  | cons head tail =>
    cases tail
    obtain ⟨g,rfl,eq⟩ := head.leaf
    exact ⟨_,g,rfl,eq⟩

private theorem Kids.word (h : Kids (.terminal ts :: xs) ys) :
    ∃ zs, ys = .terminal ts :: zs ∧ Kids xs zs := by
  cases h with
  | cons head rest => rw [head.terminal]; exact ⟨_,rfl,rest⟩

private theorem Kids.arg (h : Kids (x :: xs) ys) :
    ∃ y zs, ys = y :: zs ∧ Moved x y ∧ Kids xs zs := by
  cases h with | cons head rest => exact ⟨_,_,rfl,head,rest⟩

private theorem Kids.skip (d : Form) (h : Kids d.args xs) :
    ∃ ys, xs = (if d.async then [.terminal d.start] else []) ++ [.terminal [d.keyword]] ++
      (if d.generator then [.terminal d.star] else []) ++ ys ∧ Kids [d.name,.terminal [d.left],
        d.parameters,.terminal [d.right],.terminal [d.openBrace],d.body,.terminal [d.closeBrace]] ys := by
  unfold Form.args at h
  cases aa : d.async <;> cases gg : d.generator
  all_goals simp only [aa,gg,ite_true,Bool.false_eq_true,ite_false,
    List.nil_append,List.cons_append] at h ⊢
  · exact h.word
  · obtain ⟨_,rfl,q⟩ := h.word; obtain ⟨_,rfl,r⟩ := q.word; exact ⟨_,rfl,r⟩
  · obtain ⟨_,rfl,q⟩ := h.word; obtain ⟨_,rfl,r⟩ := q.word; exact ⟨_,rfl,r⟩
  · obtain ⟨_,rfl,q⟩ := h.word; obtain ⟨_,rfl,r⟩ := q.word
    obtain ⟨_,rfl,z⟩ := r.word; exact ⟨_,rfl,z⟩

private theorem Form.move {d : Form} (valid : d.Good) (step : Moved d.node out) :
    ∃ e : Form, out = e.node ∧ e.Good := by
  obtain ⟨shape,pY,pA,bY,bA⟩ := valid
  obtain ⟨span,_,rfl,kids⟩ := step.production (by
    unfold Form.kind; cases d.async <;> cases d.generator <;> decide)
  obtain ⟨_,rfl,k0⟩ := kids.skip d
  cases a : d.async <;> cases g : d.generator
  all_goals
    obtain ⟨_,_,rfl,idMove,k1⟩ := k0.arg
    obtain ⟨_,rfl,k2⟩ := k1.word
    obtain ⟨_,_,rfl,paramMove,k3⟩ := k2.arg
    obtain ⟨_,rfl,k4⟩ := k3.word
    obtain ⟨_,rfl,k5⟩ := k4.word
    obtain ⟨_,_,rfl,bodyMove,k6⟩ := k5.arg
    obtain ⟨_,rfl,k7⟩ := k6.word
    cases k7
    obtain ⟨name,rfl,_⟩ := idMove.leaf
    obtain ⟨ps,rfl,penv,layout⟩ := paramMove.parameters shape
    simp only [Form.body,Form.bodyFrame,a,g,ite_true,Bool.false_eq_true,ite_false,
      Bool.false_or,Bool.true_or] at bodyMove
  · obtain ⟨code,rfl,benv⟩ := bodyMove.leaf
    refine ⟨{d with span,binding := name,params := ps,code},?_,layout,?_,?_,?_,?_⟩
    · simp [Form.node,Form.args,Form.name,Form.parameters,Form.body,Form.bodyFrame,Form.kind,a,g]
    all_goals simp [penv,benv,pY,pA,bY,bA]
  all_goals
    obtain ⟨wrapper,code,rfl,benv⟩ := bodyMove.wrapper (by decide)
    refine ⟨{d with span,binding := name,params := ps,code,wrapper},?_,layout,?_,?_,?_,?_⟩
    · simp [Form.node,Form.args,Form.name,Form.parameters,Form.body,Form.bodyFrame,Form.kind,
        Form.block,Frame.node,a,g]
    all_goals simp [penv,benv,pY,pA,bY,bA]

/-- The proof uses only the licensed production, refinement and ASI
restoration. In a nested declaration there need be no outer Script
statement path, and an enclosing function can permit ReturnStatement. -/
theorem from_refinement {u rest : Grammar.Stream} {ys : List Node} {z : Node} {marks : List Bool}
    (licensed : SourceAgreement.Localization.Licensed c k ρ u rest ys) (step : Refines c (.production k u ρ ys) z)
    (eq : Node.production k ts ρ xs = restoreSpans marks z)
    (off : ρ .Default = false) (m : k ∈ kinds) :
    ∃ d : Form, Node.production k ts ρ xs = d.node ∧ d.Good := by
  obtain ⟨_,e,ok⟩ := raw m licensed off
  rw [e] at step
  rw [eq]
  exact Form.move ok (.restored step marks)

theorem from_origin (origin : Origin c (.production k ts ρ xs)) (off : ρ .Default = false)
    (m : k ∈ kinds) : ∃ d : Form, Node.production k ts ρ xs = d.node ∧ d.Good := by
  obtain ⟨_,_,_,_,ms,licensed,step,eq⟩ := origin.invert
  exact from_refinement licensed step eq off m

theorem shape (req : Request r n y s k) (m : k ∈ kinds) :
    ∃ d : Form, s.tree = d.node ∧ d.Good := by
  obtain ⟨_,_,_,leaf⟩ := req.production
  have off := (located req m leaf).2
  have origin := req.original
  rw [leaf] at origin ⊢
  exact from_origin origin off m

end Ecma262.Runtime.StatementAudit.Hoistable
