module

public import Ecma262.Runtime.StatementAudit.SwitchItems

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar ScriptSyntax LoopAudit LabelAudit SourceCode SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y z : Node} {s child : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path pos : List Nat}
    {k nt : NT} {q : Labels.Check} {sw : Bool}

private def routeKinds := [NT.StatementListItem,.Statement,.BreakableStatement,.SwitchStatement]

private theorem parent (m : nt ∈ wrappers) (e : Edge c nt ρ k σ) (child : k ∈ routeKinds) :
    nt ∈ [NT.StatementListItem,.Statement,.BreakableStatement] := by
  let step := fun (row : Rule) => match row.rhs with
    | [.call key _] => !routeKinds.contains key ||
        [NT.StatementListItem,.Statement,.BreakableStatement].contains nt
    | _ => false
  have ok : (productions c nt).all step := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,mem,args,rhs,_⟩ := e
  have yes := List.all_eq_true.mp ok _ mem
  simpa [step,rhs,child] using yes

private theorem focused (p : Focus c nt x path tail s) (sym : s.tree.symbol = some .SwitchStatement) :
    nt ∈ routeKinds ∧ (Reach q {} n {} x → Reach q {} n {} s.tree) := by
  induction p with
  | leaf =>
    cases sym
    exact ⟨by decide,id⟩
  | next w e _ ih =>
    specialize ih sym
    have k := parent w e ih.1
    refine ⟨List.mem_append_left [NT.SwitchStatement] k,fun reach => ih.2 (.step reach ?_ (.head _))⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;> simp [LabelAudit.route,Node.symbol,Scope.clear,Scope.promote]

private theorem reach (req : Request r n y s .SwitchStatement)
    (trace : Trace s path x) (q : Labels.Check) :
    ∃ b, Reach q {} n {switch := b} x := by
  induction trace with
  | root =>
    obtain ⟨_,_,_,_,_,_,rfl,d,p⟩ := req.direct
    exact ⟨false,(focused p req.tag).2 (d.reach (.step (.step .root rfl (.head _)) rfl (.head _)))⟩
  | child _ level index ih =>
    obtain ⟨b,seen⟩ := ih
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
    rcases level with rfl|rfl|rfl|rfl|rfl
    · exact ⟨true,.step seen rfl (List.mem_of_getElem? index)⟩
    all_goals
      refine ⟨b,.step seen ?_ (List.mem_of_getElem? index)⟩
      simp [LabelAudit.route,Node.symbol,Scope.clear]

private theorem direct (p : Direct x path z pos) (first : Reach q {} n {switch := sw} x) :
    Reach q {} n {switch := sw} z := by
  induction p with
  | first => exact .step first rfl (.head _)
  | prior _ ih => exact ih (.step first rfl (.head _))
  | last => exact .step first rfl (.tail _ (.head _))

private theorem jump (req : Request r n y s .SwitchStatement) (trace : Trace s path x)
    (d : Direct x path z pos) (p : Focus (base r) .StatementListItem z pos false child)
    (sym : child.tree.symbol = some k) (kind : k ∈ immediate) (q : Labels.Check) :
    ∃ b, Reach q {} n {switch := b} child.tree := by
  obtain ⟨b,h⟩ := reach req trace q
  have seen := direct d h
  obtain ⟨_,_,_,eq⟩ := p.actual sym
  rw [eq]
  cases p.immediatePath kind eq with
  | base => exact ⟨_,seen⟩
  | item =>
    have one := Reach.step seen (inner := {switch := b}) rfl (.head _)
    exact ⟨b,.step one (by simp [LabelAudit.route,Node.symbol,Scope.clear]) (.head _)⟩

private theorem cleanLabels (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) : LabelAudit.Clean (config r (base r) n) n := by
  obtain ⟨_,_,_,_,_,_,rfl,_,_⟩ := req.direct
  exact (clean_iff _ _).mp (labels_checked ok)

theorem noContinue (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (trace : Trace s path x)
    (d : Direct x path z pos) (p : Focus (base r) .StatementListItem z pos false child)
    (sym : child.tree.symbol = some .ContinueStatement) : False := by
  obtain ⟨_,h⟩ := jump req trace d p sym (by decide) .nesting
  exact Bool.false_ne_true ((cleanLabels ok req).continueNested h sym)

private theorem bare (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (trace : Trace s path x)
    (d : Direct x path z pos) (p : Focus (base r) .StatementListItem z pos false child)
    (sym : child.tree.symbol = some .BreakStatement) :
    child.tree.children.find? (·.symbol == some .LabelIdentifier) = none := by
  obtain ⟨_,h⟩ := jump req trace d p sym (by decide) .breaks
  cases label : child.tree.children.find? (·.symbol == some .LabelIdentifier) with
  | none => rfl
  | some labelNode =>
    obtain ⟨i,atLabel⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some label)
    obtain ⟨_,atJump⟩ := reach_occurrence h
    obtain ⟨_,val⟩ := label_name ok (occurrence_child atJump atLabel)
      (by simpa using List.find?_some label)
    exact (List.not_mem_nil ((cleanLabels ok req).breakTarget h sym label val)).elim

/-- A break that is itself a direct switch-clause item cannot carry
a label in a top-level switch. Its compiler flag is consumed later. -/
theorem breakItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (trace : Trace s path x)
    (d : Direct x path z pos) (p : Focus (base r) .StatementListItem z pos false child)
    (sym : child.tree.symbol = some .BreakStatement) (origin : Origin (base r) child.tree) :
    Part r opts (config r (base r) n) z child := by
  obtain ⟨_,_,_,eq⟩ := p.actual sym
  have label := bare ok req trace d p sym
  have target := p.immediatePath (by decide) eq
  rw [eq] at origin label
  obtain ⟨row,m,tags⟩ := (origin.layout (by decide) (by decide)).row
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · change _ = [Tag.word,.word] at tags
    simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at tags
    obtain ⟨t,_,rfl,a,u,_,rfl,b,rfl⟩ := tags
    cases t <;> try contradiction
    cases u <;> try contradiction
    cases target
    exact ⟨{code := .break none,freeBreak := true},by rw [eq,p.not_tail rfl];rfl,
      ⟨.same {},rfl,rfl,rfl⟩,rfl,rfl⟩
  · change _ = [Tag.word,.call .LabelIdentifier _,.word] at tags
    simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at tags
    obtain ⟨t,_,rfl,a,u,_,rfl,b,_,_,rfl,_,rfl⟩ := tags
    cases t <;> try contradiction
    cases u <;> cases b
    contradiction

theorem simpleItem (p : Focus c .StatementListItem z pos false child)
    (sym : child.tree.symbol = some k) (kind : k ∈ simpleKinds)
    (origin : Origin c child.tree) (ready : ChildrenReady r opts cfg child.tree.children child.path) :
    Part r opts cfg z child := by
  obtain ⟨_,_,_,eq⟩ := p.actual sym
  have target := p.immediatePath (List.mem_append_left _ kind) eq
  rw [eq] at origin ready
  obtain ⟨a,action⟩ := (origin.simple kind).action ready
  refine ⟨plain a,by rw [eq,p.not_tail rfl];exact action.compiled,?_,rfl,?_⟩
  · cases target with
    | base => contradiction
    | item =>
      simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl <;> exact ⟨.same {},rfl,rfl,rfl⟩
  · cases target with
    | base => contradiction
    | item => rfl

def ReducedReady (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop :=
  (∀ {p t v ns}, Visit r n s p (.production .Expression t v ns) →
    ∃ e, compile r opts (.production .Expression t v ns) p (config r (base r) n) false =
      .ok (.expr e)) ∧
  ∀ {p t v ns}, Visit r n s p (.production .StatementList t v ns) →
    ∀ z pos child, Direct (.production .StatementList t v ns) p z pos →
    Focus (base r) .StatementListItem z pos false child →
    Origin (base r) child.tree → AnnexC.occurrence n child.path.reverse = some child.tree →
    Inherit n child.path child.tree → StatementErrors.containsUsing z = false →
    ∀ k ∈ pending, child.tree.symbol = some k →
      if k ∈ simpleKinds then ChildrenReady r opts (config r (base r) n) child.tree.children child.path
      else Part r opts (config r (base r) n) z child

theorem ready_of_reduced (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement) (reduced : ReducedReady r opts n s) :
    Ready r opts n y s .SwitchStatement := by
  refine fun _ => ⟨reduced.1,?_⟩
  intro path t v ns visit z pos child d p origin found mode clear
  obtain ⟨_,_,_,k,m,sym⟩ := p.location
  by_cases b : k = .BreakStatement
  · subst k
    exact breakItem ok req visit.trace d p sym origin
  have ct : k ≠ .ContinueStatement := fun h =>
    noContinue ok req visit.trace d p (by rw [sym,h])
  have ret : k ≠ .ReturnStatement := fun h => origin.no_return (by rw [sym,h])
  by_cases h : k = .EmptyStatement ∨ k = .DebuggerStatement
  · have simple : k ∈ simpleKinds := by rcases h with rfl|rfl <;> decide
    apply simpleItem p sym simple origin
    obtain ⟨_,_,_,eq⟩ := p.actual sym
    rw [eq] at origin ⊢
    exact (origin.simple simple).vacuous h
  have mem : k ∈ pending := by simp [pending,m,ct,b,ret,(not_or.mp h).1,(not_or.mp h).2]
  have done := reduced.2 visit z pos child d p origin found mode clear k mem sym
  split at done
  next simple => exact simpleItem p sym simple origin done
  next => exact done

end Ecma262.Runtime.StatementAudit.Switch
