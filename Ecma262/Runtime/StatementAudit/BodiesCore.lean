module

public import Ecma262.Runtime.ExpressionCoverage.Script
public import Ecma262.Runtime.StatementAudit.BodiesCoreJumps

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

open SourceAgreement.Localization (tag Tag)

/-- Inspect the immediate Statement only. Labels and jump targets are
validated by the enclosing script checks, independently of this test. -/
def simpleChild : Node → Bool
  | .production .Statement _ _ [.production j ..] =>
    simpleKinds.contains j || [NT.BreakStatement,.ContinueStatement].contains j
  | .production .Statement .. => false
  | _ => true

def simpleBody (node : Node) := node.children.all simpleChild

private theorem off (req : Request r n y s k) (kind : k ∈ kinds)
    (mem : Node.production .Statement us σ ys ∈ s.tree.children) : σ .Return = false := by
  obtain ⟨t,v,ns,leaf⟩ := req.production
  have origin := req.original
  rw [leaf] at origin mem
  have parent : v .Return = false := by
    obtain ⟨_,_,_,raw,step,eq⟩ := origin
    cases raw with
    | licensed _ _ flag => cases step <;> cases eq <;> exact flag
  obtain ⟨row,m,tags⟩ := (req.layout (by rintro rfl; contradiction) leaf).row
  have found := List.mem_map_of_mem (f := tag) mem
  change _ ∈ List.map tag ns at found
  rw [tags] at found
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  all_goals
    cases List.mem_singleton.mp m
    simp [tag,SourceAgreement.Localization.Layouts.symbol] at found
    subst σ
    exact parent

private theorem inherited (req : Request r n y s k) (kind : k ∈ kinds)
    (pos : s.tree.children[i]? = some x) : Inherit n (i::s.path) x := by
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,req.inheritance,List.singleton_append]
  obtain ⟨_,_,_,eq⟩ := req.production
  rw [eq] at pos ⊢
  simp only [StrictMode.atPath,pos]
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl <;> cases outer <;> cases x <;> rfl

theorem expression_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n) (found : AnnexC.occurrence n path.reverse = some x)
    (same : Inherit n path x) (p : Called (base r) x) (sym : x.symbol = some .Expression) :
    ∃ e, compile r opts x path (config r (base r) n) false = .ok (.expr e) := by
  have input : ExpressionCoverage.Input (ExpressionCoverage.script r opts n) .Expression x :=
    ⟨p.retained sym,valid_script ok found same⟩
  exact (clean.typed ⟨_,found⟩ (by decide) (by decide) input).expression _ _

theorem simple_children_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n) (found : AnnexC.occurrence n path.reverse = some (.production j us σ ys))
    (same : Inherit n path (.production j us σ ys)) (origin : Origin (base r) (.production j us σ ys))
    (kind : j ∈ simpleKinds) :
    ChildrenReady r opts (config r (base r) n) ys path := by
  have simple := origin.simple kind
  have layout := origin.layout (by
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> decide) (by rintro rfl; contradiction)
  intro i x pos sym
  have mem := List.mem_of_getElem? pos
  apply expression_with ok clean (by rw [List.reverse_cons];exact occurrence_child found pos) _ _ sym
  · intro outer rest
    rw [List.reverse_cons,List.append_assoc,same,List.singleton_append]
    simp only [StrictMode.atPath,Node.children,pos]
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> cases outer <;> cases x <;> rfl
  · cases x with
    | terminal => contradiction
    | production => exact layout.calls _ mem _ _ _ _ rfl
    | token => cases simple <;> simp at mem

theorem simple_ready_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (found : AnnexC.occurrence n path.reverse =
      some (.production .Statement ts ρ [.production j us σ ys]))
    (same : Inherit n path (.production .Statement ts ρ [.production j us σ ys]))
    (edge : Edge (base r) .Statement ρ j σ)
    (origin : Origin (base r) (.production j us σ ys))
    (kind : j ∈ simpleKinds) :
    StatementReady r opts (config r (base r) n) k
      (.production .Statement ts ρ [.production j us σ ys]) path := by
  have leaf : j ∈ leaves := by
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> decide
  have via : Focus (base r) .Statement
      (.production .Statement ts ρ [.production j us σ ys]) path false
      ⟨.production j us σ ys,0::path,false⟩ := .next (by decide) edge (.leaf leaf)
  have children := simple_children_with ok clean (path := 0::path)
    (by rw [List.reverse_cons]; exact occurrence_child found rfl)
    (same.child (by decide) rfl) origin kind
  obtain ⟨a,action⟩ := (origin.simple kind).action children
  unfold StatementReady
  rw [via.compile_eq]
  refine ⟨plain a,.same {},action.compiled,?_,rfl,fun _ => ⟨rfl,rfl⟩⟩
  simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> rfl

private theorem statement (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (clean : ExpressionCoverage.Script.Supply r opts n) (test : simpleBody s.tree = true)
    (mem : Node.production .Statement ts ρ xs ∈ s.tree.children)
    (called : Called (base r) (.production .Statement ts ρ xs))
    (found : AnnexC.occurrence n path.reverse = some (.production .Statement ts ρ xs))
    (same : Inherit n path (.production .Statement ts ρ xs)) :
    StatementReady r opts (config r (base r) n) k (.production .Statement ts ρ xs) path := by
  have noReturn := off req kind mem
  obtain ⟨_,_,_,_,marks,p,step,eq⟩ := (called.origin noReturn (by decide)).invert
  have chain : Chain (base r) (Origin (base r)) .Statement (.production .Statement ts ρ xs) := by
    rw [eq]
    exact (generated (.inl (by decide)) p ⟨noReturn,by decide⟩).restored step marks
  cases chain with
  | base m => contradiction
  | wrap _ edge sub =>
    have simple := List.all_eq_true.mp test _ mem
    simp only [simpleChild,Bool.or_eq_true,List.contains_iff_mem,List.mem_cons,
      List.not_mem_nil,or_false] at simple
    cases sub with
    | base _ origin =>
      rcases simple with regular|jump
      · exact simple_ready_with ok clean found same edge origin regular
      · exact jump_ready ok req kind mem edge origin jump
    | wrap m _ _ =>
      simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at simple
      rcases simple with (rfl|rfl|rfl|rfl)|(rfl|rfl) <;> contradiction

theorem ready_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (clean : ExpressionCoverage.Script.Supply r opts n) (test : simpleBody s.tree = true) :
    Ready r opts n y s k := by
  intro i x pos called found
  have same := inherited req kind pos
  refine ⟨expression_with ok clean found same called,fun tag => ?_⟩
  obtain ⟨_,_,_,rfl⟩ := (show ExpressionCoverage.Input (ExpressionCoverage.script r opts n)
    .Statement x from ⟨called.retained tag,valid_script ok found same⟩).shape
  exact statement ok req kind clean test (List.mem_of_getElem? pos) called found same

theorem local_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (clean : ExpressionCoverage.Script.Supply r opts n) (test : simpleBody s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_with ok req kind clean test)

theorem expression_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : core n = true) (found : AnnexC.occurrence n path.reverse = some x)
    (same : Inherit n path x) (p : Called (base r) x) (sym : x.symbol = some .Expression) :
    ∃ e, compile r opts x path (config r (base r) n) false = .ok (.expr e) :=
  expression_with ok (.of_core clean) found same p sym

theorem simple_children (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : core n = true) (found : AnnexC.occurrence n path.reverse = some (.production j us σ ys))
    (same : Inherit n path (.production j us σ ys)) (origin : Origin (base r) (.production j us σ ys))
    (kind : j ∈ simpleKinds) :
    ChildrenReady r opts (config r (base r) n) ys path :=
  simple_children_with ok (.of_core clean) found same origin kind

theorem simple_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : core n = true)
    (found : AnnexC.occurrence n path.reverse =
      some (.production .Statement ts ρ [.production j us σ ys]))
    (same : Inherit n path (.production .Statement ts ρ [.production j us σ ys]))
    (edge : Edge (base r) .Statement ρ j σ)
    (origin : Origin (base r) (.production j us σ ys))
    (kind : j ∈ simpleKinds) :
    StatementReady r opts (config r (base r) n) k
      (.production .Statement ts ρ [.production j us σ ys]) path :=
  simple_ready_with ok (.of_core clean) found same edge origin kind

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (clean : core n = true) (test : simpleBody s.tree = true) :
    Ready r opts n y s k :=
  ready_with ok req kind (.of_core clean) test

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (clean : core n = true) (test : simpleBody s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_with ok req kind (.of_core clean) test

end Ecma262.Runtime.StatementAudit.Bodies
