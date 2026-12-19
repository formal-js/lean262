module

public import Ecma262.Runtime.ForOfAudit.Head

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords
open ArgumentAudit (inspect run_inspect followed_assoc)

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {kind : IterationKind}
  {h final : Heap} {pending : Completion} {op : AwaitOp}

def consume (δ : Dispatch) (r : Realm) (v : Value) : Effect (Option Value) :=
  followed (ArgumentAudit.expectObject v) fun result =>
  followed (ArgumentAudit.completed δ r result) fun done =>
    if done then success none else
    followed (method δ result (.get (key "value") (.object result))) fun x => success (some x)

theorem run_consume (v : Value) :
    run δ (Interfaces.consumeResult r v) = consume δ r v := by
  simp only [Interfaces.consumeResult,consume,Bind.bind,run_bind,ArgumentAudit.run_object_required,
    ArgumentAudit.run_complete]
  congr 1
  funext obj
  congr 1
  funext done
  cases done <;> simp only [Bool.false_eq_true,ite_false,ite_true,iteratorValue,Runtime.get,
    pure,run_bind,run_invoke,run_done]

def next (δ : Dispatch) (r : Realm) (it : IteratorRecord) (kind : IterationKind) :
    Effect (Option Value) :=
  followed (dispatchCall δ it.nextMethod (.object it.iterator) []) fun result =>
    match kind with
    | .asyncIterate ops => followed (run δ (ops.awaitOp result)) (consume δ r)
    | _ => consume δ r result

theorem run_next (it : IteratorRecord) (kind : IterationKind) :
    run δ (forNext r it kind) = next δ r it kind := by
  cases kind with
  | enumerate | iterate =>
    change run δ (Program.bind (call it.nextMethod (.object it.iterator)) (Interfaces.consumeResult r)) = _
    simp only [run_bind,run_call,run_consume]; rfl
  | asyncIterate ops =>
    change run δ (Program.bind (call it.nextMethod (.object it.iterator))
      (fun answer => Program.bind (ops.awaitOp answer) (Interfaces.consumeResult r))) = _
    simp only [run_bind,run_call,run_consume]; rfl

def returnCall (δ : Dispatch) (it : IteratorRecord) (op : AwaitOp) : Effect (Option Value) :=
  followed (DestructuringAudit.returnMethod δ it) fun
    | none => success none
    | some fn =>
      followed (dispatchCall δ (.object fn) (.object it.iterator) []) fun result =>
      followed (run δ (op result)) fun value => success (some value)

theorem synchronous :
    returnCall δ it Program.done = DestructuringAudit.cleanup δ it := by
  simp only [returnCall,DestructuringAudit.cleanup,run_done,followed_success]
  congr 1

def inner (r : Realm) (it : IteratorRecord) (op : AwaitOp) : Program (Option Value) := do
  let recv := Value.object it.iterator
  let some fn ← getMethod r recv (key "return") | return none
  let answer ← call (.object fn) recv
  return some (← op answer)

theorem run_inner (it : IteratorRecord) (op : AwaitOp) :
    run δ (inner r it op) = returnCall δ it op := by
  simp only [inner,returnCall,Bind.bind,run_bind,DestructuringAudit.run_returnMethod]
  congr 1
  funext fn
  cases fn
  · exact run_done _
  · simp only [pure,run_bind,run_done,run_call]

def encode : Completion → Outcome Completion
  | .throw v => .error (.thrown v)
  | .returnValue v => .error (.returned v)
  | other => .ok other

/-- Pending throw wins even over a failed lookup or a rejected await.
For other completions a failed return method wins, and a normal
non-object result causes a new TypeError. -/
def decideClose (r : Realm) (pending : Completion) (result : Outcome (Option Value)) :
    Effect Completion :=
  match pending with
  | .throw v => success (.throw v)
  | other =>
    match result with
    | .error err => LoopAudit.reify r (.error err)
    | .ok none | .ok (some (.object _)) => success other
    | .ok (some _) => LoopAudit.reify r (.error (.fault .typeError))

theorem precedence (r : Realm) (c : Completion) (out : Outcome (Option Value)) :
    LoopAudit.reify r (IteratorRecord.closeDecision (encode c) out) = decideClose r c out := by
  rcases out with err|(_|(_|_|_|_|_|_|_|_)) <;> cases c <;> rfl

def close (δ : Dispatch) (r : Realm) (it : IteratorRecord) (kind : IterationKind)
    (pending : Completion) : Effect Completion :=
  match kind with
  | .enumerate => success pending
  | .iterate => inspect (DestructuringAudit.cleanup δ it) (decideClose r pending)
  | .asyncIterate ops => inspect (returnCall δ it ops.awaitOp) (decideClose r pending)

theorem closing (it : IteratorRecord) (op : AwaitOp) (c : Completion) :
    run δ (completed r (it.closeWith r (encode c) op)) =
      inspect (returnCall δ it op) (decideClose r c) := by
  change run δ (completed r (Program.bind (inner r it op).capture
    (fun out => Program.endWith (IteratorRecord.closeDecision (encode c) out)))) = _
  rw [LoopAudit.run_completed,run_inspect,run_inner]
  funext h final out
  apply propext
  constructor
  · rintro ⟨_,_,⟨_,result,ran,done⟩,rest⟩
    cases done
    exact ⟨_,_,ran,precedence r c result ▸ rest⟩
  · rintro ⟨_,result,ran,rest⟩
    rw [← precedence] at rest
    exact ⟨_,_,⟨_,_,ran,.done⟩,rest⟩

theorem run_close (it : IteratorRecord) (kind : IterationKind) (c : Completion) :
    run δ (closeAfterLoop r it kind c) = close δ r it kind c := by
  cases kind with
  | enumerate => exact run_done _
  | iterate =>
    rw [close,← synchronous]
    refine Eq.trans ?_ (closing it Program.done c); cases c <;> rfl
  | asyncIterate ops =>
    refine Eq.trans ?_ (closing (δ := δ) (r := r) it ops.awaitOp c); cases c <;> rfl

theorem throw_precedence (reason : Value) :
    Runs δ h (completed r (it.closeWith r (encode (.throw reason)) op)) final out ↔
      (∃ answer, returnCall δ it op h final answer) ∧ out = .ok (.throw reason) := by
  change run δ _ _ _ _ ↔ _
  rw [closing]
  constructor
  · rintro ⟨_,result,ran,rfl,rfl⟩
    exact ⟨⟨_,ran⟩,rfl⟩
  · rintro ⟨⟨_,ran⟩,rfl⟩
    exact ⟨_,_,ran,rfl,rfl⟩

end Ecma262.Runtime.ForOfAudit
