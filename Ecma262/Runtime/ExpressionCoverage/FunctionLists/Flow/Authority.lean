module

public import Ecma262.Grammar.Labels.Weakening
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Active
public import Ecma262.Runtime.ExpressionCoverage.Directive.Base

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar SourceCode StrictMode AnnexC ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {r : Realm} {opts : Options} {root x y n : Node} {src : Source}
  {path : List Nat}

theorem Permits.down (p : Permits ctx root) (pos : Within root x) : Permits ctx x :=
  ⟨Exceptions.Annex.Checked.down p.catches pos,fun here => p.withBody (pos.trans here),
   fun here => p.initialized (pos.trans here),fun tag here => p.blocks tag (pos.trans here),
   fun here => p.conditional (pos.trans here)⟩

def Scope (x : Node) : Prop :=
  x.symbol = some .FunctionBody ∨ x.symbol = some .ClassStaticBlockBody

structure Certified (ctx : Context) (root : Node) : Prop extends Permits ctx root where
  labels : ∀ {y}, Within root y → Scope y → validLabelsFor ctx.cfg y = true

theorem Certified.down (p : Certified ctx root) (pos : Within root x) : Certified ctx x :=
  ⟨p.toPermits.down pos,fun loc => p.labels (pos.trans loc)⟩

variable {entry : Entry}

def outer (entry : Entry) (f : Features) (n : Node) :=
  entry.origin.initial n || (entry.config f).moduleGoal || hasUseStrictDirective n

/-- Reuse precisely the statement check from this occurrence, including
the mode argument computed by traversal of the entire source. -/
private theorem local_checked {f : Features} {q : Bool}
    (ok : CheckedTree entry f src n) (found : occurrence n path = some x)
    (query : atPath (outer entry f n) n path = some q) :
    validStatementNode {entry.config f with strict := q} f.callTargets f.catchVariables x = .ok () ∧
    (Scope x → validLabelsFor {entry.config f with strict := q} x = true) := by
  have checked := ok.checks
  have complete := ok.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have stmts := checked.2.1
  unfold validStatements at stmts
  simp only [stable,complete,ite_true] at stmts
  obtain ⟨good,scope⟩ := (sequence_ok _ _).mp (checked_at stmts found query)
  refine ⟨good,?_⟩
  intro tag
  have checkedLabels : (if validLabelsFor {entry.config f with strict := q} x
      then .ok () else if StatementErrors.oversizedLabel x
      then .error .stringLimit else .error .syntaxError : ModuleResult Unit) = .ok () := by
    rcases tag with tag|tag <;> rw [tag] at scope <;> exact scope
  split at checkedLabels
  · assumption
  · split at checkedLabels <;> contradiction

def Aligned (ctx : Context) (entry : Entry) :=
  ctx.cfg = {entry.config (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict}

def AtMode (ctx : Context) (entry : Entry) (n : Node) (path : List Nat) :=
  ctx.cfg.strict = true → atPath (outer entry (sourceFeatures ctx.realm ctx.opts) n) n path = some true

theorem validation_at (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n path = some x) (mode : AtMode ctx entry n path)
    (same : Aligned ctx entry) (pos : Within x y) :
    ∃ q, accepted ctx.realm ctx.opts {ctx.cfg with strict := q} y = .ok () ∧
      (Scope y → validLabelsFor {ctx.cfg with strict := q} y = true) ∧
      (q = false → ctx.cfg.strict = false) := by
  obtain ⟨_,sub⟩ := pos
  have site := occurrence_append found sub
  obtain ⟨q,query⟩ := Classes.mode_at site
    (outer entry (sourceFeatures ctx.realm ctx.opts) n) false
  have pass := local_checked ok site query
  refine ⟨q,?_,?_,?_⟩
  · unfold accepted
    rw [same]
    simpa [Entry.config,sourceFeatures] using pass.1
  · rw [same]; exact pass.2
  · intro eq
    cases strict : ctx.cfg.strict
    · rfl
    have atSite := Directive.extend found sub _ _ (mode strict)
    rw [atSite] at query
    cases query; contradiction

theorem permissions (ok : CheckedTree entry (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n path = some x) (mode : AtMode ctx entry n path)
    (same : Aligned ctx entry) : Certified ctx x := by
  refine ⟨⟨Exceptions.Annex.checked ok ⟨_,found⟩,?_,?_,?_,?_⟩,?_⟩
  · intro ts ρ xs pos
    obtain ⟨q,good,_,lower⟩ := validation_at ok found mode same pos
    cases q
    · rw [← lower rfl] at good; exact good
    · simp [accepted,validStatementNode,Node.symbol] at good
  · intro ts ρ xs pos yes
    obtain ⟨q,good,_,lower⟩ := validation_at ok found mode same pos
    have hit := (ForInOf.Annex.accepted_iff (ctx := {ctx with cfg.strict := q}) yes).mp good
    cases q
    · rw [← lower rfl] at hit; exact hit
    · simp [ForInOf.Annex.enabled] at hit

  · intro k ts ρ xs kind pos
    obtain ⟨q,good,_,lower⟩ := validation_at ok found mode same pos
    exact Blocks.of_site kind good lower
  · intro ts ρ xs pos has
    obtain ⟨q,good,_,lower⟩ := validation_at ok found mode same pos
    have aligned : ctx.cfg.annexB = ctx.realm.browser := by
      rw [same];rfl
    have allowed : q = false ∧ ctx.cfg.annexB = true ∧ ctx.cfg.moduleGoal = false := by
      apply Classical.byContradiction
      intro bad
      have stop : (!(!(q || ctx.cfg.moduleGoal) && (ctx.cfg.annexB || ctx.realm.browser))) = true := by
        rw [← aligned]
        cases a : ctx.cfg.annexB <;> cases m : ctx.cfg.moduleGoal <;> cases q <;>
          first | rfl | exact False.elim (bad ⟨rfl,a,m⟩)
      simp only [accepted,validStatementNode,Node.symbol,Bool.or_comm ctx.cfg.moduleGoal,stop,has,
        Bool.and_true,Bool.true_and,ite_true] at good
      contradiction
    obtain ⟨rfl,on,script⟩ := allowed
    have off := lower rfl
    rw [← off] at good
    exact ⟨by simp [on,script,off],good⟩
  · intro y pos tag
    obtain ⟨q,_,scope,lower⟩ := validation_at ok found mode same pos
    refine validLabelsFor_weaken (weak := ctx.cfg) (scope tag) ?_ rfl rfl
    intro on
    cases q
    · exact False.elim (Bool.noConfusion (on.symm.trans (lower rfl)))
    · rfl

theorem scriptMode : outer .script (sourceFeatures r opts) n = scriptIsStrict n := by
  simp [outer,scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]

def extended (x : Node) :=
  active.accepts x || match x with
  | .production .StatementListItem .. => treeWith true false x
  | _ => false

theorem supplied (s : ParameterOperands.Supply ctx root) (checks : StaticSeries.Checked root)
    (p : Permits ctx root) : Supplied ctx extended root := by
  intro x pos valid yes
  rcases Bool.or_eq_true_iff.mp yes with old|extra
  · exact active.compile s checks x pos valid old
  split at extra
  · refine ⟨⟨_,_,_,rfl⟩,?_⟩
    intro path tail
    obtain ⟨_,done⟩ := compileWith s checks (fun _ => p) pos valid extra path tail
    exact done.item
  · contradiction

theorem included_items (test : items active.accepts x = true) : items extended x = true := by
  fun_induction items active.accepts x
  · rw [items]; exact Bool.or_eq_true_iff.mpr (.inl test)
  · rename_i ih
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
    rw [items,ih left]
    exact Bool.or_eq_true_iff.mpr (.inl right)
  · contradiction

theorem included (old : body active.accepts x = true) : body extended x = true := by
  have keep {x : Node} (h : ordinary active.accepts x = true) : ordinary extended x = true := by
    unfold ordinary at h
    split at h <;> first | contradiction | rfl | exact included_items h
  unfold body at old ⊢
  split at old <;> exact keep old

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
