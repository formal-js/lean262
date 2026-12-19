module

public import Ecma262.Runtime.StatementAudit.Bodies
public import Ecma262.Runtime.StatementAudit.Expression
public import Ecma262.Runtime.ExpressionCoverage.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bodies
open Grammar ScriptSyntax LoopAudit SourceCode Declarations
open ExpressionCoverage (Within core core_typed valid_script Typed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}

open LabelAudit
open SourceAgreement.Localization (Tag)
variable {q : Labels.Check}

private def routeKinds := [NT.StatementListItem,.Statement,.BreakableStatement,.IterationStatement] ++ kinds

private theorem parent (m : nt ∈ wrappers) (e : Edge c nt ρ k σ) (child : k ∈ routeKinds) :
    nt ∈ [NT.StatementListItem,.Statement,.BreakableStatement,.IterationStatement] := by
  let step := fun (row : Rule) => match row.rhs with
    | [.call key _] => !routeKinds.contains key ||
        [NT.StatementListItem,.Statement,.BreakableStatement,.IterationStatement].contains nt
    | _ => false
  have ok : (productions c nt).all step := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,mem,args,rhs,_⟩ := e
  have yes := List.all_eq_true.mp ok _ mem
  simpa [step,rhs,child] using yes

private theorem focused (p : Focus c nt x path tail s) (sym : s.tree.symbol = some k) (m : k ∈ kinds) :
    nt ∈ routeKinds ∧ (∀ b, Reach q {} n {loop := b} x → ∃ b, Reach q {} n {loop := b} s.tree) := by
  induction p with
  | leaf =>
    cases sym
    exact ⟨List.mem_append_right _ m,fun b h => ⟨b,h⟩⟩
  | next w e _ ih =>
    specialize ih sym
    have parentKind := parent w e ih.1
    refine ⟨List.mem_append_left kinds parentKind,fun b seen => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at parentKind
    rcases parentKind with rfl|rfl|rfl|rfl
    · exact ih.2 b (.step seen rfl (.head _))
    · exact ih.2 b (.step seen (by simp [LabelAudit.route,Node.symbol,Scope.clear]) (.head _))
    · exact ih.2 b (.step seen (by simp [LabelAudit.route,Node.symbol,Scope.promote,Scope.clear]) (.head _))
    · exact ih.2 true (.step seen rfl (.head _))

private theorem reach (req : Request r n y s k) (kind : k ∈ kinds) (q : Labels.Check) :
    ∃ b, Reach q {} n {loop := b} s.tree ∧ (k = .WithStatement → b = false) := by
  have sym := req.tag
  obtain ⟨ts,us,ρ,σ,x,_,rfl,d,p⟩ := req.direct
  by_cases eq : k = .WithStatement
  · subst k
    exact ⟨false,d.to_leaf p (by decide) sym q,fun _ => rfl⟩
  obtain ⟨b,h⟩ := (focused (n := tree ts us ρ σ x) (q := q) p sym kind).2 false
    (d.reach (.step (.step .root rfl (.head _)) rfl (.head _)))
  exact ⟨b,h,fun h => (eq h).elim⟩

private theorem jumpReach (req : Request r n y s k) (kind : k ∈ kinds)
    (pos : Node.production .Statement ts ρ [x] ∈ s.tree.children)
    (q : Labels.Check) (m : q ∈ [.nesting,.breaks,.continues]) :
    ∃ b, Reach q {} n {loop := b} x ∧ (k = .WithStatement → b = false) := by
  obtain ⟨b,seen,control⟩ := reach req kind q
  have via := Reach.step seen (inner := {loop := b}) (by
    simp only [LabelAudit.route,req.tag]
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind m
    rcases kind with rfl|rfl|rfl <;> rcases m with rfl|rfl|rfl <;> rfl) pos
  exact ⟨b,.step via (by simp [LabelAudit.route,Node.symbol,Scope.clear]) (.head _),control⟩

/-- A jump supplied directly as the body of a top-level loop cannot
name any label. Neither kind of jump can be the corresponding body of
a top-level with-statement, which introduces no iteration target. -/
theorem legal_jump (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (pos : Node.production .Statement ts ρ [x] ∈ s.tree.children)
    (jump : x.symbol = some .BreakStatement ∨ x.symbol = some .ContinueStatement) :
    x.children.find? (·.symbol == some .LabelIdentifier) = none ∧ k ≠ .WithStatement := by
  have clean : LabelAudit.Clean (config r (base r) n) n := by
    obtain ⟨_,_,_,_,_,_,rfl,_,_⟩ := req.direct
    exact (clean_iff _ _).mp (labels_checked ok)
  obtain ⟨b,h,ctl⟩ := jumpReach req kind pos .nesting (by simp)
  cases label : x.children.find? (·.symbol == some .LabelIdentifier) with
  | none =>
    refine ⟨rfl,fun eq => ?_⟩
    cases ctl eq
    rcases jump with br|cont
    · rcases clean.breakNested h br label with yes|bad <;> contradiction
    · have yes := clean.continueNested h cont
      contradiction
  | some name =>
    obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some label)
    obtain ⟨_,atJump⟩ := reach_occurrence h
    obtain ⟨_,val⟩ := label_name ok (occurrence_child atJump loc)
      (by simpa using List.find?_some label)
    rcases jump with br|cont
    · obtain ⟨_,seen,_⟩ := jumpReach req kind pos .breaks (by simp)
      exact (List.not_mem_nil (clean.breakTarget seen br label val)).elim
    · obtain ⟨_,seen,_⟩ := jumpReach req kind pos .continues (by simp)
      exact (List.not_mem_nil (clean.continueTarget seen cont label val)).elim

theorem jump_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (pos : Node.production .Statement ts ρ [.production j us σ xs] ∈ s.tree.children)
    (edge : Edge (base r) .Statement ρ j σ)
    (origin : Origin (base r) (.production j us σ xs))
    (jump : j = .BreakStatement ∨ j = .ContinueStatement) :
    StatementReady r opts (config r (base r) n) k
      (.production .Statement ts ρ [.production j us σ xs]) path := by
  obtain ⟨bare,loop⟩ := legal_jump ok req kind pos
    (by rcases jump with rfl|rfl <;> simp [Node.symbol])
  have leaf : j ∈ leaves := by rcases jump with rfl|rfl <;> decide
  have via : Focus (base r) .Statement
      (.production .Statement ts ρ [.production j us σ xs]) path false
      ⟨.production j us σ xs,0::path,false⟩ := .next (by decide) edge (.leaf leaf)
  unfold StatementReady
  rw [via.compile_eq]
  obtain ⟨row,m,tags⟩ := (origin.layout leaf (by rcases jump with rfl|rfl <;> decide)).row
  rcases jump with rfl|rfl
  all_goals
    change row ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    case' inr =>
      change _ = [Tag.word,.call .LabelIdentifier _,.word] at tags
      simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at tags
      obtain ⟨t,_,rfl,a,u,_,rfl,b,_,_,rfl,_,rfl⟩ := tags
      cases t <;> try contradiction
      cases u <;> cases b
      contradiction
    change _ = [Tag.word,.word] at tags
    simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at tags
    obtain ⟨t,_,rfl,a,u,_,rfl,b,rfl⟩ := tags
    cases t <;> try contradiction
    cases u <;> try contradiction
  · exact ⟨{code := .break none,freeBreak := true},.same {},rfl,rfl,rfl,
      fun eq => (loop eq).elim⟩
  · exact ⟨{code := .continue none,freeContinue := true},.same {},rfl,rfl,rfl,
      fun eq => (loop eq).elim⟩

end Ecma262.Runtime.StatementAudit.Bodies
