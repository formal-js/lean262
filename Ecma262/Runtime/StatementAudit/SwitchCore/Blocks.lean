module

public import Ecma262.Runtime.StatementAudit.SwitchCore.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar SourceCode ScriptSyntax LoopAudit
open ExpressionCoverage.Script (Supply)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {c cfg : Config} {n x y : Node} {s : Site}
    {path pos : List Nat} {ts us : Stream} {ρ σ : Env}
    {xs : List Node} {ps : List ScriptBody}

private theorem finish (p : Focus c .StatementListItem y pos false s)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs])
    (done : compile r opts (.production .Block us σ xs) (0::s.path) cfg false =
      .ok (.block (Blocks.result (Blocks.legacy r cfg) ps) (Blocks.lex ps)))
    (names : Blocks.Normal (.production .Block us σ xs) ps) (closed : Blocks.Closed ps)
    (clear : StatementErrors.containsUsing y = false) :
    Part r opts cfg y s := by
  refine ⟨Blocks.result (Blocks.legacy r cfg) ps,?_,?_,closed.flags.2,clear.symm⟩
  · rw [leaf,p.not_tail rfl]; exact Blocks.enclose done
  · cases p.immediatePath (by decide) leaf
    exact Blocks.innerNames names

theorem blockPart (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (p : Focus (base r) .StatementListItem y pos false s)
    (sym : s.tree.symbol = some .BlockStatement)
    (found : AnnexC.occurrence n s.path.reverse = some s.tree)
    (same : Inherit n s.path s.tree) (origin : Origin (base r) s.tree)
    (test : Blocks.simpleTree s.tree = true) (clear : StatementErrors.containsUsing y = false) :
    Part r opts (config r (base r) n) y s := by
  obtain ⟨_,_,_,leaf,form⟩ := Blocks.of_origin origin sym
  cases form with
  | empty =>
    exact finish p leaf (Blocks.empty (Blocks.validAt ok found same leaf) rfl) Blocks.Normal.empty
      (by simp [Blocks.Closed]) clear
  | @body list _ _ _ _ formed =>
    have ready : Blocks.Ready r opts n y s .BlockStatement :=
      Blocks.ready_of_nested ok (Blocks.nested_with ok clean test)
    have each : Blocks.Each r opts (config r (base r) n) (base r) list (1::0::s.path) := by
      obtain ⟨loc,mode⟩ := Blocks.innerAt found same leaf
      intro z idx site direct focused
      exact ready rfl _ _ _ _ _ _ _ leaf _ _ _ direct focused
        (focused.evidence (direct.generated formed))
        (focused.found (direct.found loc))
        (focused.inherit_mode (direct.inherit_mode mode))
    obtain ⟨_,ord⟩ := order formed (1::0::s.path) false
    obtain ⟨_,done,names,closed⟩ := Blocks.assemble ord each
    exact finish p leaf (Blocks.body (Blocks.validAt ok found same leaf) rfl (names.enclose ord) done)
      (names.enclose ord) closed clear

end Ecma262.Runtime.StatementAudit.Switch
