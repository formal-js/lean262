module

public import Ecma262.Runtime.StatementAudit.LabelledCore.Nested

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

variable {ps : List ScriptBody}
open Blocks (Normal Closed result legacy lex)

private def BlockResult (r : Realm) (opts : Options) (n : Node) (ts : Grammar.Stream) (ρ : Env)
    (s : Site) : Prop :=
  ∃ sc names, scopes (.production .Statement ts ρ [s.tree]) = .ok sc ∧
    sc.top.lexicalSources = [] ∧ namesOf sc.top.variables = .ok names ∧
    Compiled r opts n s.tree s.path names

private theorem finish_block
    (leaf : s.tree = .production .BlockStatement us σ [.production .Block vs τ xs])
    (done : compile r opts (.production .Block vs τ xs) (0::s.path) (config r (base r) n) false =
      .ok (.block (result (legacy r (config r (base r) n)) ps) (lex ps)))
    (scope : Normal (.production .Block vs τ xs) ps) (closed : Closed ps) :
    BlockResult r opts n ts ρ s := by
  obtain ⟨sc,eq,_,v⟩ := scope
  refine ⟨Scopes.same sc.normal.onlyVars,Blocks.vars ps,?_,rfl,v,
    result (legacy r (config r (base r) n)) ps,?_,rfl,rfl,closed.flags.1,closed.flags.2,rfl⟩
  · rw [leaf]
    change (do return Scopes.same (← scopes (.production .Block vs τ xs)).normal.onlyVars :
        Declarations.Result) = _
    rw [eq];rfl
  · rw [leaf]; exact Blocks.enclose done

private theorem assemble_block (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Blocks.NestedReady r opts n s.tree s .BlockStatement)
    (origin : Origin (base r) s.tree)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (mode : Inherit n s.path s.tree)
    (tag : s.tree.symbol = some .BlockStatement) :
    BlockResult r opts n ts ρ s := by
  obtain ⟨_,_,_,leaf,form⟩ := Blocks.of_origin origin tag
  cases form with
  | empty =>
    exact finish_block leaf (Blocks.empty (Blocks.validAt ok found mode leaf) rfl) Normal.empty
      (by simp [Closed])
  | @body list _ _ _ _ formed =>
    have inner : Blocks.Each r opts (config r (base r) n) (base r) list (1::0::s.path) := by
      intro child index childSite d q
      obtain ⟨listPos,listMode⟩ := Blocks.innerAt found mode leaf
      exact Blocks.nestedPart ok ready (.first leaf d q) q (q.evidence (d.generated formed))
        (q.found (d.found listPos)) (q.inherit_mode (d.inherit_mode listMode))
    obtain ⟨_,ord⟩ := order formed (1::0::s.path) false
    obtain ⟨_,done,names,jumps⟩ := Blocks.assemble ord inner
    exact finish_block leaf (Blocks.body (Blocks.validAt ok found mode leaf) rfl (names.enclose ord) done)
      (names.enclose ord) jumps

private theorem block_of_nested (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : Blocks.NestedReady r opts n (.production .BlockStatement us σ xs)
      ⟨.production .BlockStatement us σ xs,0::path,false⟩ .BlockStatement)
    (edge : Edge (base r) .Statement ρ .BlockStatement σ)
    (origin : Origin (base r) (.production .BlockStatement us σ xs))
    (loc : Visit n path (.production .Statement ts ρ [.production .BlockStatement us σ xs])) :
    Complete r opts n (.production .Statement ts ρ [.production .BlockStatement us σ xs]) path := by
  have via : Focus (base r) .Statement (.production .Statement ts ρ [.production .BlockStatement us σ xs])
      path false ⟨.production .BlockStatement us σ xs,0::path,false⟩ :=
    .next (by decide) edge (.leaf (by decide))
  obtain ⟨sc,names,h,lexical,vars,part,done,flags⟩ :=
    assemble_block (s := ⟨.production .BlockStatement us σ xs,0::path,false⟩) (ts := ts) (ρ := ρ)
      ok ready origin (via.found loc.found) (via.inherit_mode loc.inherited) rfl
  exact ⟨sc,names,h,lexical,vars,part,(via.compile_eq _ _ _).trans done,flags⟩

theorem block (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : Blocks.simpleTree (.production .BlockStatement us σ xs) = true)
    (edge : Edge (base r) .Statement ρ .BlockStatement σ)
    (origin : Origin (base r) (.production .BlockStatement us σ xs))
    (loc : Visit n path (.production .Statement ts ρ [.production .BlockStatement us σ xs])) :
    Complete r opts n (.production .Statement ts ρ [.production .BlockStatement us σ xs]) path :=
  block_of_nested ok (Blocks.nested_with ok clean test) edge origin loc

theorem block_chain (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (req : Request r n y s .LabelledStatement)
    (seen : Reached n s (.production .BlockStatement us σ xs))
    (test : blockTree (.production .BlockStatement us σ xs) = true)
    (edge : Edge (base r) .Statement ρ .BlockStatement σ)
    (origin : Origin (base r) (.production .BlockStatement us σ xs))
    (loc : Visit n path (.production .Statement ts ρ [.production .BlockStatement us σ xs])) :
    Complete r opts n (.production .Statement ts ρ [.production .BlockStatement us σ xs]) path :=
  block_of_nested ok (nested_ready ok req clean seen test) edge origin loc

end Ecma262.Runtime.StatementAudit.Labelled
