module

public import Ecma262.Runtime.StatementAudit.LabelledCore.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ScriptSyntax SourceCode LabelAudit LoopAudit Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {c cfg : Config} {n x y z tree idNode body : Node}
    {s : Site} {path start : List Nat} {k j : NT} {ts us vs a b : Grammar.Stream}
    {ρ σ τ : Env} {xs ys : List Node} {src : Source}

def endPoint (x : Node) :=
  x.symbol.any simpleKinds.contains || namedBreak x ||
    (x.symbol == some .BlockStatement && blockTree x)

/-- A label chain ending in a statement. The grammar supplies the
wrappers. Name matching and the jump's target come from the enclosing
Script checks, so this test does not reimplement identifier decoding. -/
def ordinary : Node → Bool
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [.production .Statement _ _ [inner]]] =>
    if inner.symbol == some .LabelledStatement then ordinary inner else endPoint inner
  | _ => false

def covered (x : Node) := ordinary x || simpleTree x

theorem Route.ordinary (steps : Route s.tree s.path tree path) (test : ordinary s.tree = true) :
    Labelled.ordinary tree = true := by
  induction steps with
  | first => exact test
  | next _ layout tag ih =>
    cases layout
    rw [Labelled.ordinary.eq_def] at ih
    simp only [LabelAudit.Kind.goal,tag,BEq.rfl,ite_true] at ih
    exact ih

theorem simple (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (loc : Visit n path (.production .Statement ts ρ [.production j us σ xs]))
    (edge : Edge (base r) .Statement ρ j σ)
    (origin : Origin (base r) (.production j us σ xs)) (kind : j ∈ simpleKinds) :
    Complete r opts n (.production .Statement ts ρ [.production j us σ xs]) path := by
  have leaf : j ∈ leaves := by
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> decide
  have via : Focus (base r) .Statement (.production .Statement ts ρ [.production j us σ xs])
      path false ⟨.production j us σ xs,0::path,false⟩ :=
    .next (by decide) edge (.leaf leaf)
  have children := Bodies.simple_children_with ok clean (path := 0::path)
    (via.found loc.found) (via.inherit_mode loc.inherited) origin kind
  obtain ⟨effect,action⟩ := (origin.simple kind).action children
  refine ⟨.same {},[],?_,rfl,rfl,plain effect,(via.compile_eq _ _ _).trans action.compiled,
    rfl,rfl,rfl,rfl,rfl⟩
  simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> rfl

private theorem endPoint_leaf (test : endPoint (.production j us σ xs) = true) : j ∈ leaves := by
  unfold endPoint at test
  simp only [Node.symbol,Option.any_some,List.contains_iff_mem,Bool.or_eq_true,
    Bool.and_eq_true_iff,beq_iff_eq,Option.some.injEq] at test
  rcases test with (simple|jump)|⟨rfl,_⟩
  · simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at simple
    rcases simple with rfl|rfl|rfl|rfl <;> decide
  · unfold namedBreak at jump
    split at jump <;> try contradiction
    rename_i eq; cases eq; decide
  · decide

theorem final_statement (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (steps : Route s.tree s.path tree path)
    (layout : LabelAudit.Layout .statement tree idNode (.production .Statement ts ρ [.production j us σ xs]))
    (named : Named (base r) .statement (.production .Statement ts ρ [.production j us σ xs]))
    (loc : Visit n (0::2::path) (.production .Statement ts ρ [.production j us σ xs]))
    (test : endPoint (.production j us σ xs) = true) :
    Complete r opts n (.production .Statement ts ρ [.production j us σ xs]) (0::2::path) := by
  have leaf := endPoint_leaf test
  change Chain _ _ _ _ at named
  cases named with
  | base => contradiction
  | wrap _ edge sub =>
    cases sub with
    | wrap w =>
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
    | base _ origin =>
      simp only [endPoint,Node.symbol,Option.any_some,List.contains_iff_mem,Bool.or_eq_true,
        Bool.and_eq_true_iff,beq_iff_eq,Option.some.injEq] at test
      rcases test with (kind|jump)|⟨rfl,h⟩
      · exact simple ok clean loc edge origin kind
      · unfold namedBreak at jump
        split at jump <;> try contradiction
        rename_i eq; cases eq
        obtain ⟨name,_,code⟩ := compile_target ok req steps layout edge loc
        exact ⟨.same {},[],rfl,rfl,rfl,{code := .break (some name)},code,rfl,rfl,rfl,rfl,rfl⟩
      · exact block_chain ok clean req (through ok (reached ok req steps) steps layout) h edge origin loc

theorem ready_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : ordinary s.tree = true) : Ready r opts n y s .LabelledStatement := by
  intro tree path steps kind idNode body layout named loc _
  have accepted := steps.ordinary test
  cases kind with
  | declaration => cases layout; contradiction
  | statement =>
    rintro ⟨t,env,j,u,v,xs,rfl,stop⟩ sc names h vars
    have last : endPoint (.production j u v xs) = true := by
      cases layout
      rw [ordinary.eq_def] at accepted
      simpa [LabelAudit.Kind.goal,Node.symbol,stop] using accepted
    obtain ⟨sc',names',eq,_,known,compiled⟩ := final_statement ok req clean steps layout named loc last
    cases Except.ok.inj (eq.symm.trans h)
    cases Except.ok.inj (known.symm.trans vars)
    exact compiled

/-- All intervening labels, their spelling checks, and the Annex B
declaration gate use the source traversal and original grammar. The
last statement additionally retains its scope and jump flags. -/
theorem local_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .LabelledStatement)
    (clean : ExpressionCoverage.Script.Supply r opts n) (test : covered s.tree = true) :
    Local r opts (config r (base r) n) y s := by
  subst k
  rcases Bool.or_eq_true_iff.mp test with trivial|decl
  · exact local_of_ready ok req rfl (ready_with ok req clean trivial)
  · exact local_core ok req rfl decl

end Ecma262.Runtime.StatementAudit.Labelled
