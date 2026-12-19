module

public import Ecma262.Runtime.RegExpExecAudit.LastIndex
public import Ecma262.Runtime.PatternAudit.Execution

@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RegExp (MatchResult)
open RegExpInstances (OrdinaryMethods)
open TemplateAudit (Arrays)
open PromiseAudit (Code)
open WeakConstructors (enter)
variable {m : MatchResult} {j : Nat}

/-- Every hit reports a start at or before its end, so result
construction never receives a reversed whole-match record. Before the
step setting lastIndex to GetStringIndex(string, inputIndex), a lastIndex
inside a surrogate pair was kept as the start and could follow the end. -/
theorem first_ordered (hit : first s slots i = .hit j m) : slots.start s j ≤ m.stop := by
  obtain ⟨_,_,eq,_,_⟩ := first_hit hit
  obtain ⟨w⟩ := PatternAudit.hit eq
  exact w.reported.1

theorem fallback (ordinary : OrdinaryMethods δ) (read : Data h obj c v w)
    (found : c.regExp = some slots)
    (shadow : c.base.own (key "exec") = some ⟨.data .undefined a,b,d⟩)
    {o : Outcome (Option ObjectId)} :
    execute δ r obj s h f o ↔ intrinsic δ r obj s h f o := by
  have readKeyEq : readKey δ obj (key "exec") h = success .undefined h := by
    funext z answer
    apply propext
    rw [readKey,←run_invoke]
    exact data_get read.found read.ordinary read.plain shadow ordinary z answer
  unfold execute
  have tag : c.regExpMatcher = true := by simp [Cell.regExpMatcher,found]
  have atKey {k : Value → Effect (Option ObjectId)} :
      followed (readKey δ obj (key "exec")) k h f o ↔ k .undefined h f o := by
    simp only [followed,readKeyEq,success]
    grind
  rw [atKey,show slot Cell.callable .undefined = success false from rfl,followed_success,ite_eq_right (by decide),object_at read.found,ite_eq_left tag]

end Ecma262.Runtime.RegExpExecAudit
