module

public import Ecma262.Runtime.DynamicEarlyAudit
public import Ecma262.Runtime.LabelAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode DynamicAudit ScriptSyntax StrictMode
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {kind : DynamicKind} {texts : List JSString} {text : JSString}
    {s : DynamicSource kind texts text} {f : Features} {t : Trees}
    {fragment node p b e : Node} {path : List Nat}

theorem stored (ok : analyze f s budget = .ok t) : Restrictions kind t.params t.body :=
  (stored_checks (accepted ok)).1

theorem stored_strict (ok : analyze f s budget = .ok t) :
    checkTree (dynamicConfig f t.body) f t.params = .ok () :=
  (stored_checks (accepted ok)).2

theorem strict_at (ok : DynamicAccepted f s p b e)
    (directive : hasUseStrictDirective b = true)
    (whereIn : fragment = p ∨ fragment = b)
    (found : AnnexC.occurrence fragment path = some node) :
    AnnexC.Checked (dynamicConfig f b) f node :=
  AnnexC.dynamic_at ok (parameter_site ok (aligned_accepted ok)) directive whereIn found

theorem labels_at (ok : DynamicAccepted f s p b e)
    (whereIn : fragment = p ∨ fragment = b)
    (found : AnnexC.occurrence fragment path = some node)
    (query : atPath ((dynamicConfig f b).strict ||
      (dynamicConfig f b).moduleGoal || hasUseStrictDirective fragment) fragment path = some modeAt)
    (boundary : LabelAudit.Boundary node.symbol) :
    LabelAudit.Clean {dynamicConfig f b with strict := modeAt} node :=
  LabelAudit.dynamic_at ok (parameter_site ok (aligned_accepted ok)) whereIn found query boundary

/-- Even if no independent body parse is supplied, successful parameter
and expression derivations determine one. The actual constructor still
performs all three parses in the specified order. -/
theorem recover_body {c : Config}
    (params : ASI.RefinedText c .FormalParameters kind.parameterFlags (UTF16.stringToCodePoints s.joined) p)
    (expression : ASI.RefinedText c kind.expressionGoal [] (UTF16.stringToCodePoints s.full) e) :
    ∃ body, ASI.RefinedText c kind.bodyGoal kind.bodyFlags (UTF16.stringToCodePoints s.bodyParse) body ∧
      operands e = some (p,body) := by
  have original := expression
  cases expression with
  | parsed lex d steps refined =>
    obtain ⟨_,_,a⟩ := assembly (s := s) d lex steps
    obtain ⟨_,body,_,parse⟩ := a.observed refined
    rw [a.cuts.observed_body (a.parameters params).1] at parse
    exact ⟨body,parse,three_parses params parse original⟩

/-- Reading both operands from the assembled expression supplies exactly
the fragments used by the public constructor. The separate validation
steps are retained, including rejection of comments split across inputs. -/
theorem constructor_operands_iff {r : Realm} {ctor : ObjectId} {nt : Option ObjectId}
    {values : List Value} {opts : ScriptSyntax.Options} {δ : Dispatch} {h final : Heap}
    (budget : Nat) :
    Runs δ h (constructor kind r ctor nt values opts) final (.ok fn) ↔
    ∃ params text, ∃ source : DynamicSource kind params text, ∃ before after ready t a code,
      Converted δ r h values.dropLast before params ∧
      Runs δ before (dynamicString r (values.getLast?.getD (.string JSString.empty))) after (.ok text) ∧
      Runs δ after (δ.host.ensureCompile (request r values.dropLast
        (values.getLast?.getD (.string JSString.empty)) source)) ready (.ok ()) ∧
      analyze (sourceFeatures r opts) source budget = .ok t ∧
      operands t.expr = some (a,code) ∧ Restrictions kind a code ∧
      checkTree (dynamicConfig (sourceFeatures r opts) code) (sourceFeatures r opts) a = .ok () ∧
      Runs δ ready (instantiate kind r (nt.getD ctor) source.full a code) final (.ok fn) := by
  rw [constructor_iff budget]
  constructor
  · rintro ⟨args,body,source,x,y,z,u,conv,bodyRun,hook,ok,made⟩
    exact ⟨args,body,source,x,y,z,u,_,_,conv,bodyRun,hook,ok,
      aligned_accepted (accepted ok),stored ok,stored_strict ok,made⟩
  · rintro ⟨args,body,source,x,y,z,u,a,code,conv,bodyRun,hook,ok,parts,_,_,made⟩
    rw [aligned_accepted (accepted ok)] at parts
    cases parts
    exact ⟨args,body,source,x,y,z,u,conv,bodyRun,hook,ok,made⟩

end Ecma262.Runtime.DynamicEarlyAudit
