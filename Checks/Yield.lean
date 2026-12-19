import Ecma262.Runtime.Yield
import Ecma262.Runtime.Laws

namespace Checks.Yield
open Ecma262 Ecma262.Runtime Ecma262.Runtime.YieldDelegate

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (r : Realm) (it : IteratorRecord) (δ : Dispatch) (h : Heap)
  {h₁ h₂ h₃ h₄ h₅ : Heap} {o inner method next : ObjectId} {value reason : Value}

def callable : Cell := {base := Ordinary.create none,callable := true}

theorem bare : evaluateYield r none false = yieldOp r .undefined := rfl

theorem ordinary_error_first (e : Abrupt) :
    evaluateYield r (some (.fail e)) false = .fail e := rfl

theorem delegated_kind_first (e : Abrupt) (asyncMode : Bool)
    (kind : Executes δ h .generatorKind h (.ok (some asyncMode))) :
    Runs δ h (evaluateYield r (some (.fail e)) true) h (.error e) :=
  .step kind .done

/-- Ordinary sync yield wraps its argument. Resumption is the result
of the yield expression, including an abrupt resumption. -/
theorem sync_yield (arg : Value) :
    yieldForKind r arg (some false) =
      Program.bind (createIterResultObject r arg false)
        (fun obj => .step (.yieldValue (.object obj)) .endWith) := by rfl

theorem async_yield (arg : Value) :
    yieldForKind r arg (some true) = Program.bind (await r arg) (asyncGeneratorYield r) := by rfl

/-- Neither a Get(value) nor a replacement wrapper is allowed on this
path. The continuation accepts all three sorts of resumption. -/
theorem sync_forwards_identity (obj : ObjectId) :
    forward r false obj =
      .step (.yieldValue (.object obj)) (fun response => .done (.inl response)) := by
  rfl

theorem async_forwards_value (obj : ObjectId) :
    forward r true obj = Program.bind (iteratorValue obj) (fun v =>
      Program.bind (asyncGeneratorYield r v).capture (fun reply => .done (.inl reply))) := by rfl

theorem async_value_throw (e : Abrupt)
    (readValue : Executes δ h (.invoke inner (.get (key "value") (.object inner))) h₁ (.error e)) :
    Runs δ h (forward r true inner) h₁ (.error e) :=
  .step readValue .done

/-- The first next call receives exactly one argument. Completion reads
the delegate's value, even when it is undefined. -/
theorem initial_next
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [.undefined])) h₁
      (.ok (.object inner)))
    (done : Executes δ h₁ (.invoke inner (.get (key "done") (.object inner))) h₂
      (.ok (.boolean true)))
    (item : Executes δ h₂ (.invoke inner (.get (key "value") (.object inner))) h₃ (.ok value)) :
    Runs δ h (YieldDelegate.run r false ⟨o,.object next,false⟩) h₃ (.ok value) := by
  exact .loop (.stop (.step (.read fn) (.step called (.step done (.step item .done))))) .done

theorem nonobject_next
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [.undefined])) h₁ (.ok .null)) :
    Runs δ h (YieldDelegate.run r false ⟨o,.object next,false⟩) h₁ (.error (.fault .typeError)) :=
  .loop (.abrupt (.step (.read fn) (.step called .done))) .done

/-- The check concerns the resolved value of the method result. An
abrupt await exits the loop without calling the delegate's throw method. -/
theorem async_next_rejects (e : Abrupt) (raw : Value)
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [.undefined])) h₁ (.ok raw))
    (rejected : Runs δ h₁ (await r raw) h₂ (.error e)) :
    Runs δ h (YieldDelegate.run r true ⟨o,.object next,false⟩) h₂ (.error e) := by
  refine .loop (.abrupt (.step (.read fn) (.step called ?_))) .done
  exact Runs.bind_abrupt (k := YieldDelegate.result r true false) rejected

theorem async_next_primitive (raw : Value)
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [.undefined])) h₁ (.ok raw))
    (waited : Runs δ h₁ (await r raw) h₂ (.ok .undefined)) :
    Runs δ h (YieldDelegate.run r true ⟨o,.object next,false⟩) h₂ (.error (.fault .typeError)) := by
  refine .loop (.abrupt (.step (.read fn) (.step called ?_))) .done
  exact Runs.bind_normal (p := await r raw) (k := YieldDelegate.result r true false) waited .done

theorem resumed_throw_done
    (lookup : Executes δ h (.invoke it.iterator (.get (key "throw") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (fn : h₁.objects method = some callable)
    (called : Executes δ h₁ (.invoke method (.call (.object it.iterator) [reason])) h₂
      (.ok (.object inner)))
    (done : Executes δ h₂ (.invoke inner (.get (key "done") (.object inner))) h₃
      (.ok (.boolean true)))
    (item : Executes δ h₃ (.invoke inner (.get (key "value") (.object inner))) h₄ (.ok value)) :
    Runs δ h (step r false it (.error (.thrown reason))) h₄ (.ok (.inr value)) := by
  exact .step lookup (.step (.read fn) (.step (.read fn)
    (.step called (.step done (.step item .done)))))

theorem resumed_return_done
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (fn : h₁.objects method = some callable)
    (called : Executes δ h₁ (.invoke method (.call (.object it.iterator) [reason])) h₂
      (.ok (.object inner)))
    (done : Executes δ h₂ (.invoke inner (.get (key "done") (.object inner))) h₃
      (.ok (.boolean true)))
    (item : Executes δ h₃ (.invoke inner (.get (key "value") (.object inner))) h₄ (.ok value)) :
    Runs δ h (step r false it (.error (.returned reason))) h₄ (.error (.returned value)) := by
  exact .step lookup (.step (.read fn) (.step (.read fn)
    (.step called (.step done (.step item .done)))))

theorem absent_return (v : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok .undefined)) :
    Runs δ h (step r false it (.error (.returned v))) h₁ (.error (.returned v)) :=
  .step lookup .done

theorem absent_async_return (v : Value)
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok .undefined))
    (waited : Runs δ h₁ (await r v) h₂ (.ok value)) :
    Runs δ h (step r true it (.error (.returned v))) h₂ (.error (.returned value)) := by
  refine .step lookup ?_
  exact Runs.bind_normal (p := await r v) (k := fun x => .fail (.returned x)) waited .done

theorem absent_throw (v : Value)
    (missing : Executes δ h (.invoke it.iterator (.get (key "throw") (.object it.iterator)))
      h₁ (.ok .undefined))
    (close : Executes δ h₁ (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₂ (.ok .undefined)) :
    Runs δ h (step r false it (.error (.thrown v))) h₂ (.error (.fault .typeError)) :=
  .step missing (.step close .done)

theorem cleanup_failure_wins (v : Value) (asyncMode : Bool) (failure : Abrupt)
    (missing : Executes δ h (.invoke it.iterator (.get (key "throw") (.object it.iterator)))
      h₁ (.ok .null))
    (close : Executes δ h₁ (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₂ (.error failure)) :
    Runs δ h (step r asyncMode it (.error (.thrown v))) h₂ (.error failure) := by
  cases asyncMode <;> exact .step missing (.step close .done)

/-- Suspending in the delegation loop preserves the exact received
completion as the input of the next iteration. -/
def resumeDelegation (r : Realm) (it : IteratorRecord) (received : Outcome Value) :=
  Program.repeatFrom received (step r false it)

theorem suspended_next
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [.undefined])) h₁
      (.ok (.object inner)))
    (done : Executes δ h₁ (.invoke inner (.get (key "done") (.object inner))) h₂
      (.ok (.boolean false))) :
    Suspends δ h (YieldDelegate.run r false ⟨o,.object next,false⟩) h₂
      (.yielding (.object inner)) (resumeDelegation r ⟨o,.object next,false⟩) := by
  refine .inLoop (resume := fun response => .done (.inl response)) ?_
  exact .step (.read fn) (.step called (.step done .yielded))

/-- An iterator can handle return by producing another element. Resuming
that suspension with next must pass the new input, even when the element
itself is the very same object as the first one. -/
theorem return_yields_again
    (lookup : Executes δ h (.invoke it.iterator (.get (key "return") (.object it.iterator)))
      h₁ (.ok (.object method)))
    (fn : h₁.objects method = some callable)
    (called : Executes δ h₁ (.invoke method (.call (.object it.iterator) [reason])) h₂
      (.ok (.object inner)))
    (done : Executes δ h₂ (.invoke inner (.get (key "done") (.object inner))) h₃
      (.ok (.boolean false))) :
    Suspends δ h (resumeDelegation r it (.error (.returned reason))) h₃
      (.yielding (.object inner)) (resumeDelegation r it) := by
  refine .inLoop (resume := fun response => .done (.inl response)) ?_
  exact .step lookup (.step (.read fn) (.step (.read fn)
    (.step called (.step done .yielded))))

theorem resumed_next (input : Value)
    (fn : h.objects next = some callable)
    (called : Executes δ h (.invoke next (.call (.object o) [input])) h₁
      (.ok (.object inner)))
    (done : Executes δ h₁ (.invoke inner (.get (key "done") (.object inner))) h₂
      (.ok (.boolean true)))
    (item : Executes δ h₂ (.invoke inner (.get (key "value") (.object inner))) h₃ (.ok value)) :
    Runs δ h (resumeDelegation r ⟨o,.object next,false⟩ (.ok input)) h₃ (.ok value) :=
  .loop (.stop (.step (.read fn) (.step called (.step done (.step item .done))))) .done

end Checks.Yield
