module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsGrammar
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Static
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.ObjectMethods
open Grammar SourceCode AnnexC StrictMode MethodDefinitionAudit LegacyAudit
open StatementAudit.Hoistable (Seen)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {k : MethodDefinitionAudit.Kind} {x n core : Node} {p : Parts} {addr : List Nat}
    {cfg : Config} {src : Source} {strict : Bool}

private theorem locate (found : occurrence n addr = some x) (query : atPath (scriptIsStrict n) n addr = some strict)
    (d : Definition k x core p) :
    ∃ path, occurrence n path = some core ∧ atPath (scriptIsStrict n) n path = some strict := by
  cases d with
  | direct => exact ⟨_,found,query⟩
  | wrapped nested layout =>
    refine ⟨addr ++ [0],StatementAudit.occurrence_child found rfl,?_⟩
    cases layout <;> try contradiction
    all_goals
      rw [Arrow.downward found query (i := 0) rfl rfl]
      cases strict <;> rfl

theorem checked (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (d : Definition k x core p) : checkFunction ctx.cfg core = .ok () := by
  obtain ⟨_,pos,here⟩ := locate found query d
  have checked := Arrow.outside ok pos here
  rw [aligned]
  cases d.layout <;> exact checked

private theorem position {outer pending : Bool}
    (found : occurrence n addr = some core) (query : atPath outer n addr pending = some strict)
    (shape : Layout k core p) (actual : k ≠ .getter) :
    occurrence n (addr ++ [k.paramsIndex]) = some (p.params k) ∧
      ∀ rest, atPath outer n (addr ++ [k.paramsIndex] ++ rest) pending =
        atPath (strict || hasUseStrictDirective (p.code k)) (p.params k) rest := by
  induction addr generalizing outer pending n with
  | cons i more ih =>
    cases pos : n.children[i]? <;> simp only [occurrence,pos,Bind.bind,Option.bind] at found
    · contradiction
    simp only [atPath,pos,Bind.bind,Option.bind] at query
    simpa only [List.cons_append,occurrence,atPath,pos,Bind.bind,Option.bind] using ih found query
  | nil =>
    cases found
    cases query
    cases shape <;> try contradiction
    all_goals refine ⟨rfl,?_⟩
    all_goals intro rest; cases outer <;> cases pending <;> try rfl
    all_goals
      simp only [MethodDefinitionAudit.Kind.paramsIndex,List.nil_append,List.cons_append,atPath,Node.children,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Bind.bind,Option.bind]
      congr 1
      all_goals apply Bool.eq_iff_iff.mpr; simp [mode,ParameterAudit.Frame.node,Parts.code,
        MethodDefinitionAudit.Kind.bodyTag,Node.symbol,childStrict,entersStrictFunction,Node.children,
        functionCode,Contains.ordinaryOrGenerator,isBody]

theorem parameter_site (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some cfg.strict)
    (d : Definition k x core p) (actual : k ≠ .getter) :
    Seen n (p.params k) (p.inner cfg k).strict := by
  obtain ⟨_,pos,here⟩ := locate found query d
  obtain ⟨occ,eqs⟩ := position pos here d.layout actual
  exact ⟨_,occ,fun rest => (eqs rest).trans (by rw [Bool.or_comm]; rfl)⟩

end Ecma262.Runtime.ExpressionCoverage.ObjectMethods
