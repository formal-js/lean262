import Ecma262.Runtime.WithAudit

namespace Checks.WithAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.WithAudit
open Ecma262.Runtime.EnvironmentRecords
open Ecma262.Runtime.ReferenceRecords (run run_done run_eval evaluateValue valueOf success
  followed_success followed_failure objectFor)
open Ecma262.Grammar

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {h final : Heap} {r : Realm} {id : EnvId} {n : JSString}
    {saved : ExecutionContext} {rest : ContextStack} {obj u : ObjectId} {v : Value}
    {δ : Dispatch} {flag : Value}

def literal (v : Value) : Evaluation := .done (.value v)

theorem eval_literal : evaluateValue δ r (literal v) = success v := by
  simp only [evaluateValue,literal,run_done,followed_success,valueOf,ReferenceRecords.get]

theorem nullish (bad : v = .undefined ∨ v = .null) (body : Statement) :
    Runs (ecmaDispatch r) h (withStatement r (literal v) body) final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  change run _ _ _ _ _ ↔ _
  rw [run_with]
  rcases bad with rfl|rfl <;>
    simp only [execution,eval_literal,followed_success,objectFor,followed_failure,ReferenceRecords.failure]

/-- Restoration on a normal, break, continue, return, throw or raw
program error. The environment record remains allocated for closures. -/
theorem immediate (top : h.contexts = saved :: rest) (free : h.envs id = none)
    (out : Outcome Completion) (obj : ObjectId) :
    Runs (ecmaDispatch r) h (withStatement r (literal (.object obj)) (.endWith out))
      (store h id (.object (record obj saved))) (updated out) := by
  have ran : Runs (ecmaDispatch r) (entered h saved rest id obj) (.endWith out)
      (entered h saved rest id obj) out := .done
  have literalVal : evaluateValue (ecmaDispatch r) r (literal (.object obj))
      h h (.ok (.object obj)) := by rw [eval_literal]; exact ⟨rfl,rfl⟩
  have result := returning literalVal (show objectFor r (.object obj) h h (.ok obj)
    from ⟨rfl,rfl⟩) top free ran entered_top rfl
  have stack : (store h id (.object (record obj saved))).contexts = saved :: rest := top
  exact (show {entered h saved rest id obj with contexts := saved :: rest} =
      store h id (.object (record obj saved)) from by rw [← stack]; rfl) ▸ result

theorem own_data (r : Realm) (k : Key) {c : Cell}
    (found : h.objects obj = some c) (ordinary : c.flavor = .ordinary)
    (plain : c.typedArray = none)
    (own : c.base.own k = some ⟨.data v w,enum,cfg⟩) :
    Runs (ecmaDispatch r) h (hasProperty obj k) h (.ok true) ∧
      Runs (ecmaDispatch r) h (get obj k) h (.ok v) := by
  have read : Executes (ecmaDispatch r) h (.invoke obj (.own k)) h
      (.ok (some ⟨.data v w,enum,cfg⟩)) := by
    refine .invoke found (body := .done (some ⟨.data v w,enum,cfg⟩)) ?_ .done
    simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody,own]
  constructor
  · refine .step (.invoke found (body := ordinaryHas obj k) ?_ (.step read .done)) .done
    simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody]
  · refine .step (.invoke found (body := ordinaryGet obj k (.object obj)) ?_ (.step read .done)) .done
    simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody]


/-- All three observations are discharged with actual ordinary methods.
The table entry's ToBoolean uses the executing realm's web options. -/
theorem filtering {c table : Cell}
    (binding : h.objects obj = some c) (ordinary : c.flavor = .ordinary)
    (plain : c.typedArray = none)
    (own : c.base.own (.str n) = some ⟨.data v w,e,f⟩)
    (symbol : c.base.own (.sym saved.realm.unscopablesSymbol) =
      some ⟨.data (.object u) w₁,e₁,f₁⟩)
    (tableAt : h.objects u = some table) (normal : table.flavor = .ordinary)
    (notTyped : table.typedArray = none)
    (entry : table.base.own (.str n) = some ⟨.data flag w₂,e₂,f₂⟩) :
    let inside := entered h saved rest id obj
    let dispatch := ecmaDispatch r
    let read := Runs dispatch inside (resolveBinding n false)
    (flag.toBoolean saved.realm.options.web = false →
      read inside (.ok ⟨.binding id n,false⟩) ∧
      Runs dispatch inside (callReceiver (.ref ⟨.binding id n,false⟩)) inside (.ok (.object obj)) ∧
      Runs dispatch inside (getValue saved.realm (.ref ⟨.binding id n,false⟩)) inside (.ok v)) ∧
    (flag.toBoolean saved.realm.options.web = true →
      ∀ after answer, Lookup dispatch saved.realm n false inside saved.lexical after answer →
        read after answer) := by
  intro inside dispatch read
  have base : inside.objects obj = some c := binding
  have aux : inside.objects u = some table := tableAt
  obtain ⟨present,value⟩ := own_data r _ base ordinary plain own
  have list := (own_data r _ base ordinary plain symbol).2
  have field := (own_data r _ aux normal notTyped entry).2
  have checked := ObjectSearch.tested (o := record obj saved) (r := saved.realm)
    present rfl list field
  constructor
  · intro available
    rw [available] at checked
    refine ⟨resolve_entered.mpr (.inl ⟨checked,rfl⟩),
      (binding_receiver entered_record).mpr ⟨rfl,rfl⟩,?_⟩
    exact (read_binding entered_record).mpr (.inl ⟨_,_,present,value⟩)
  · intro blocked after answer next
    rw [blocked] at checked
    exact resolve_entered.mpr (.inr (.inl ⟨_,checked,next⟩))


/-- A complete evaluation of with (obj) name; whenever the name
resolves and reads successfully. Both lookup and read use the compiled
identifier evaluator and can change the heap. -/
theorem identifier_statement (top : h.contexts = saved :: rest) (free : h.envs id = none)
    (found : Runs (ecmaDispatch r) (entered h saved rest id obj)
      (resolveBinding n false) mid (.ok ref))
    (readValue : Runs (ecmaDispatch r) mid (getValue saved.realm (.ref ref)) after (.ok v))
    (frame : after.contexts = now :: stack) (same : now.variableEnv = saved.variableEnv) :
    Runs (ecmaDispatch r) h
      (withStatement saved.realm (literal (.object obj))
        (expressionStatement saved.realm ((Syntax.identifierExpr false n.val).eval saved.realm)))
      {after with contexts := {now with lexical := saved.lexical} :: stack}
      (.ok (.normal (some v))) := by
  have value : evaluateValue (ecmaDispatch r) saved.realm (literal (.object obj))
      h h (.ok (.object obj)) := by rw [eval_literal]; exact ⟨rfl,rfl⟩
  have ran : Runs (ecmaDispatch r) (entered h saved rest id obj)
      (expressionStatement saved.realm ((Syntax.identifierExpr false n.val).eval saved.realm))
      after (.ok (.normal (some v))) := by
    simp only [Syntax.identifierExpr,dite_eq_left n.property]
    exact (Runs.bind_normal (Runs.bind_normal found .done) readValue).bind_normal .done
  exact returning value (show objectFor saved.realm (.object obj) h h (.ok obj) from
    ⟨rfl,rfl⟩) top free ran frame same


/-- A throwing symbol lookup exits through restoration without reading
either a table entry or the identifier's value. -/
theorem throwing_symbol (top : h.contexts = saved :: rest) (free : h.envs id = none)
    (present : Runs (ecmaDispatch r) (entered h saved rest id obj)
      (hasProperty obj (.str n)) mid (.ok true))
    (thrown : Runs (ecmaDispatch r) mid (get obj (.sym saved.realm.unscopablesSymbol))
      after (.error err))
    (frame : after.contexts = now :: stack) (same : now.variableEnv = saved.variableEnv) :
    Runs (ecmaDispatch r) h
      (withStatement saved.realm (literal (.object obj))
        (expressionStatement saved.realm ((Syntax.identifierExpr false n.val).eval saved.realm)))
      {after with contexts := {now with lexical := saved.lexical} :: stack}
      (.error err) := by
  have value : evaluateValue (ecmaDispatch r) saved.realm (literal (.object obj))
      h h (.ok (.object obj)) := by rw [eval_literal]; exact ⟨rfl,rfl⟩
  have bad : Runs (ecmaDispatch r) (entered h saved rest id obj) (resolveBinding n false)
      after (.error err) :=
    resolve_entered.mpr (.inr (.inr ⟨_,.listFailed present rfl thrown,rfl⟩))
  have ran : Runs (ecmaDispatch r) (entered h saved rest id obj)
      (expressionStatement saved.realm ((Syntax.identifierExpr false n.val).eval saved.realm))
      after (.error err) := by
    simp only [Syntax.identifierExpr,dite_eq_left n.property]
    exact bad.bind_abrupt.bind_abrupt.bind_abrupt
  exact returning value (show objectFor saved.realm (.object obj) h h (.ok obj) from
    ⟨rfl,rfl⟩) top free ran frame same

/-- A host-supplied raw Statement can remove the executing frame. The
draft description assumes it has returned to the frame, so the live
premise cannot be dropped for arbitrary raw programs. -/
def dropFrame : Statement := do
  Program.issue (.replaceContexts [])
  return .normal none

theorem raw_frame (top : h.contexts = saved :: rest) (free : h.envs id = none) :
    ¬ ReturnsToFrame (ecmaDispatch r) r (literal (.object obj)) dropFrame h := by
  intro frame
  have value : evaluateValue (ecmaDispatch r) r (literal (.object obj))
      h h (.ok (.object obj)) := by rw [eval_literal]; exact ⟨rfl,rfl⟩
  have drop : Runs (ecmaDispatch r) (entered h saved rest id obj) dropFrame
      {entered h saved rest id obj with contexts := []} (.ok (.normal none)) :=
    .step .replaceContexts .done
  obtain ⟨_,_,back,_⟩ := frame value (show objectFor r (.object obj) h h (.ok obj) from
    ⟨rfl,rfl⟩) top free drop
  contradiction

end Checks.WithAudit
