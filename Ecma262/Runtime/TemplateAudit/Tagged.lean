module

public import Ecma262.Runtime.TemplateAudit.Registry
public import Ecma262.Runtime.ArgumentAudit.Evaluation
public import Ecma262.Runtime.CallAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ReferenceRecords CallAudit

variable {δ : Dispatch} {r : Realm} {site : TemplateSite} {parts : List TemplatePart}
  {tag : Evaluation} {subs : List Evaluation} {tail : Bool} {literal : Node}
  {h final : Heap} {out : Outcome Operand}

/-- The original operand fixes the receiver even when GetValue
converts a computed property key. There is no direct-eval branch for
a tag whose value is the intrinsic eval. -/
def callTag (δ : Dispatch) (r : Realm) (tag : Evaluation) (lookup : Program ObjectId)
    (subs : List Evaluation) (tail : Bool) : Effect Value :=
  followed (run δ tag) fun original =>
  followed (valueOf δ r original) fun fn =>
  followed (receiver original) fun recv =>
  followed (run δ lookup) fun obj =>
  followed (ArgumentAudit.arguments δ r (subs.map ArgumentItem.single) []) fun values =>
  handoff δ fn recv (.object obj :: values) tail

def applyTag (r : Realm) (tag : Evaluation) (lookup : Program ObjectId)
    (subs : List Evaluation) (tail : Bool) : Evaluation := do
  let (fn,ref) ← readOperand r (← tag)
  let args : Arguments := do
    let obj ← lookup
    return .object obj :: (← substitutionEvaluation r subs)
  return .value (← evaluateCall fn ref args tail)

theorem apply_iff (lookup : Program ObjectId) :
    run δ (applyTag r tag lookup subs tail) = valueResult (callTag δ r tag lookup subs tail) := by
  simp only [applyTag,Bind.bind,pure,run_bind,callTag,valueResult,valueOf,← run_get,
    followed_assoc,followed_success]
  congr 1
  funext source
  apply on_success
  rintro _ _ ⟨fn,post⟩ read
  have same : receiver post = receiver source := by
    rw [← run_receiver (δ := δ),← run_receiver (δ := δ),receiver_stable read]
  simp only [run_evaluateCall,same,after_arguments,run_bind,run_done,ArgumentAudit.run_substitutions,
    followed_assoc,followed_success]

/-- Applies to both MemberExpression and CallExpression. An abrupt
result at any stage preserves the heap at that stage and skips the
rest, including callability and tail preparation. -/
theorem tagged :
    Runs δ h (taggedTemplate r tag site parts subs tail) final out ↔
      ∃ result, callTag δ r tag (getTemplateObject r site parts) subs tail h final result ∧
        out = result.map Operand.value := by
  change run δ (applyTag r tag (getTemplateObject r site parts) subs tail) h final out ↔ _
  rw [apply_iff,valueResult_iff]

/-- The translator uses a source node directly. The equivalence does
not require TV or TRV to fit in a String at an unreachable site. -/
theorem translated :
    Runs δ h (LiteralBounds.taggedTemplate r tag site literal subs tail) final out ↔
      ∃ result, callTag δ r tag (LiteralBounds.getTemplateObject r site literal) subs tail
        h final result ∧ out = result.map Operand.value := by
  change run δ (applyTag r tag (LiteralBounds.getTemplateObject r site literal) subs tail) h final out ↔ _
  rw [apply_iff,valueResult_iff]

theorem extracted_tag (converted : templateParts literal = some parts) :
    Runs δ h (LiteralBounds.taggedTemplate r tag site literal subs tail) final out ↔
      ∃ result, callTag δ r tag (getTemplateObject r site parts) subs tail h final result ∧
        out = result.map Operand.value := by
  rw [LiteralBounds.taggedTemplate_eq converted,tagged]

/-- A substitution can throw after the first lookup has installed
both arrays. Every later visit must still receive the same object. -/
theorem abrupt_substitution {ready : Heap} {fn : Value}
    (registered : h.realms r.identity = some r)
    (lookup : Runs δ h (getTemplateObject r site parts) ready (.ok obj))
    (err : Runs δ ready (substitutionEvaluation r subs) final (.error e)) :
    Runs δ h (taggedTemplate r (.done (.value fn)) site parts subs tail) final (.error e) ∧
      Exact δ final (getTemplateObject r site parts) final obj := by
  refine ⟨?_,fun _ _ => reuse registered lookup err⟩
  rw [tagged]
  refine ⟨.error e,?_,rfl⟩
  simp only [callTag,run_done,valueOf,ReferenceRecords.get,receiver,followed_success]
  refine .inl ⟨ready,obj,lookup,?_⟩
  rw [← ArgumentAudit.run_substitutions]
  exact .inr ⟨e,err,rfl⟩

end Ecma262.Runtime.TemplateAudit
