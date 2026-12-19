import Ecma262.Runtime.JSONScriptEvaluation
import Checks.JSONParse

namespace Checks.JSONScriptEvaluation
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem duplicate_proto (r : Realm) (h : Heap) (obj : ObjectId) (fresh : h.objects obj = none) :
    let text := lit "{\"__proto__\":null,\"__proto__\":true}"
    let protoKey := key "__proto__"
    let base := Ordinary.create (some r.objectProto)
    let first := base.put protoKey ⟨.data .null true,true,true⟩
    let last := first.put protoKey ⟨.data (.boolean true) true,true,true⟩
    let h₁ := h.set obj {base}
    let h₂ := h₁.set obj {base := first}
    ∃ node t, Script.Derived r text node t ∧
      Runs (objectDispatch r) h (Script.parseFromScript r node .undefined)
        (h₂.set obj {base := last}) (.ok (.object obj)) := by
  intro text protoKey base first last h₁ h₂
  have doc : Parser.document r.options.roundUp text =
      some (.object [(lit "__proto__",.atom (lit "null") .null),
        (lit "__proto__",.atom (lit "true") (.boolean true))]) := rfl
  obtain ⟨_,node,t,_,_,d,_⟩ :=
    Script.derive r text ((JSONText.exact _ _).mp ⟨_,doc⟩)
  refine ⟨node,t,d,?_⟩
  rw [← d.parse]
  exact JSONParse.proto_data r h obj fresh

theorem literal (r : Realm) (s : JSString) (doc : Parser.document r.options.roundUp s =
    some (.atom src v)) :
    ∃ node, Script.Derived r s node (.atom src v) ∧
      ∀ (δ : Dispatch) (h : Heap), Runs δ h (Script.evaluate r node) h (.ok ⟨node,v⟩) := by
  obtain ⟨_,node,t,_,_,d,_⟩ :=
    Script.derive r s ((JSONText.exact _ _).mp ⟨_,doc⟩)
  have eq := Option.some.inj (d.doc.symm.trans doc)
  subst t
  refine ⟨node,d,fun δ h => ?_⟩
  rw [Script.result_iff d.projects doc,parseJSON,doc]
  exact .done

theorem invalid_before_reviver (r : Realm) (reviver : Value) :
    JSON.parse r (.string (lit "[1,]")) reviver = .raise .syntaxError := by
  have bad : ¬JSONText.Text (UTF16.stringToCodePoints (lit "[1,]")) :=
    (JSONText.rejected r.options.roundUp _).mp rfl
  rcases Script.all_inputs r (lit "[1,]") with ⟨_,go⟩ | ⟨_,_,d,_⟩
  · exact go reviver
  · exact False.elim (bad d.text)

end Checks.JSONScriptEvaluation
