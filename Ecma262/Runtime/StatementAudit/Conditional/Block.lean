module

public import Ecma262.Runtime.StatementAudit.Core
public import Ecma262.Runtime.StatementAudit.BlocksCore
public import Ecma262.Runtime.StatementAudit.Hoistable.Core

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open ExpressionCoverage.Script (Supply)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y : Node} {s t root : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path : List Nat} {k : NT} {i : Nat}
    {ps : List ScriptBody}

def BlockResult (r : Realm) (opts : Options) (cfg : Config) (t : Site) : Prop :=
  ∃ sc, scopes t.tree = .ok sc ∧ ∃ part : ScriptBody,
    compile r opts t.tree t.path cfg false = .ok (.body part) ∧
    namesOf sc.normal.variables = .ok (part.variables.flatMap IR.VarDecl.names) ∧
    part.freeBreak = false ∧ part.freeContinue = false

private theorem encloseBlock
    (leaf : t.tree = .production .BlockStatement ts ρ [.production .Block us σ xs])
    (compiled : compile r opts (.production .Block us σ xs) (0::t.path) cfg false =
      .ok (.block (Blocks.result (Blocks.legacy r cfg) ps) (Blocks.lex ps)))
    (names : Blocks.Normal (.production .Block us σ xs) ps) (jumps : Blocks.Closed ps) :
    BlockResult r opts cfg t := by
  obtain ⟨sc,eq,_,v⟩ := names
  refine ⟨sc,?_,Blocks.result (Blocks.legacy r cfg) ps,?_,v,jumps.flags.1,jumps.flags.2⟩
  · rw [leaf]; exact eq
  · rw [leaf]
    exact Blocks.enclose compiled

theorem block_result (ok : Accepted .script (sourceFeatures r opts) src n) (clean : Supply r opts n)
    (origin : Origin (base r) t.tree) (tag : t.tree.symbol = some .BlockStatement)
    (found : AnnexC.occurrence n t.path.reverse = some t.tree) (same : Inherit n t.path t.tree)
    (test : Blocks.simpleTree t.tree = true) :
    BlockResult r opts (config r (base r) n) t := by
  obtain ⟨_,_,_,leaf,form⟩ := Blocks.of_origin origin tag
  cases form with
  | empty =>
    exact encloseBlock leaf (Blocks.empty (Blocks.validAt ok found same leaf) rfl)
      Blocks.Normal.empty (by simp [Blocks.Closed])
  | @body list _ _ _ _ formed =>
    have ready : Blocks.Ready r opts n n t .BlockStatement :=
      Blocks.ready_of_nested ok (Blocks.nested_with ok clean test)
    have each : Blocks.Each r opts (config r (base r) n) (base r) list (1::0::t.path) := by
      obtain ⟨loc,mode⟩ := Blocks.innerAt found same leaf
      intro z idx site direct focused
      exact ready rfl _ _ _ _ _ _ _ leaf _ _ _ direct focused
        (focused.evidence (direct.generated formed))
        (focused.found (direct.found loc))
        (focused.inherit_mode (direct.inherit_mode mode))
    obtain ⟨_,ord⟩ := order formed (1::0::t.path) false
    obtain ⟨_,done,names,closed⟩ := Blocks.assemble ord each
    exact encloseBlock leaf (Blocks.body (Blocks.validAt ok found same leaf) rfl
      (names.enclose ord) done) (names.enclose ord) closed

theorem Step.block (p : Step r n s i x t) (sym : t.tree.symbol = some .BlockStatement)
    (proof : BlockResult r opts cfg t) : StatementReady r opts cfg x (i::s.path) := by
  obtain ⟨sc,names,part,done,eq,br,ct⟩ := proof
  refine ⟨part,by rw [p.focus.compile_eq,p.focus.not_tail rfl,done],?_,br,ct⟩
  obtain ⟨ts,ρ,xs,leaf⟩ := p.focus.actual sym
  rw [leaf] at names
  cases p.focus.immediatePath (by decide) leaf with
  | stmt =>
    unfold varDeclaredNames
    change (do namesOf (← (do return Scopes.same (← scopes (.production .BlockStatement ts ρ xs)).normal.onlyVars : Declarations.Result)).normal.variables) = _
    rw [names]
    exact eq

end Ecma262.Runtime.StatementAudit.Conditional
