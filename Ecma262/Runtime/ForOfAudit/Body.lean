module

public import Ecma262.Runtime.ForOfAudit.Iterator
public import Ecma262.Runtime.ForOfAudit.Target

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords
open LoopAudit (Advances Iterations Step)

variable {δ : Dispatch} {r : Realm} {target : ForTarget} {expr : Evaluation} {stmt : Statement}
  {it : IteratorRecord} {kind : IterationKind} {labels : List JSString} {w : Option AwaitOp}
  {outer : Option EnvId} {h mid last final : Heap} {prior v : Value} {c : Completion}
  {out : Outcome Completion}

/-- Only a completed assignment/binding and statement evaluation reaches
the loop-continuation test. The iteration accumulator is filled in before
calling return, and a targeted continue in this label set never closes. -/
def step (δ : Dispatch) (r : Realm) (outer : Option EnvId) (target : ForTarget)
    (stmt : Statement) (it : IteratorRecord) (kind : IterationKind) (labels : List JSString)
    (w : Option AwaitOp) : Step := fun prior =>
  followed (next δ r it kind) fun
    | none => success (.inr (.normal (some prior)))
    | some v =>
      followed (targetStep δ r outer target v stmt w) fun c =>
        if Advances labels c then success (.inl (c.value.getD prior))
        else followed (close δ r it kind (c.updateEmpty prior)) fun result => success (.inr result)

def process (r : Realm) (outer : Option EnvId) (target : ForTarget) (stmt : Statement)
    (it : IteratorRecord) (kind : IterationKind) (labels : List JSString) (w : Option AwaitOp)
    (prior : Value) (item : Option Value) : Program (Value ⊕ Completion) := do
  let some v := item | return .inr (.normal (some prior))
  let result ← forStep r outer target v stmt w
  unless result.loopContinues labels do
    return .inr (← closeAfterLoop r it kind (result.updateEmpty prior))
  return .inl (result.value.getD prior)

def iteration (r : Realm) (outer : Option EnvId) (target : ForTarget) (stmt : Statement)
    (it : IteratorRecord) (kind : IterationKind) (labels : List JSString) (w : Option AwaitOp)
    (prior : Value) : Program (Value ⊕ Completion) :=
  Program.bind (forNext r it kind) (process r outer target stmt it kind labels w prior)

theorem run_iteration (prior : Value) :
    run δ (iteration r outer target stmt it kind labels w prior) =
      step δ r outer target stmt it kind labels w prior := by
  rw [iteration,run_bind,run_next,step]
  congr 1
  funext item
  cases item
  · exact run_done _
  simp only [process,Bind.bind,run_bind,run_target]
  congr 1
  funext result
  by_cases yes : Advances labels result
  · have pos := (LoopAudit.continues labels result).mpr yes
    simp only [pos,yes,ite_true,pure,run_done]
  · have neg := Bool.eq_false_iff.mpr (mt (LoopAudit.continues labels result).mp yes)
    simp only [neg,yes,ite_false,Bool.false_eq_true,pure,run_bind,run_close,run_done]

def body (δ : Dispatch) (r : Realm) (target : ForTarget) (stmt : Statement) (it : IteratorRecord)
    (kind : IterationKind) (labels : List JSString) (w : Option AwaitOp) : Effect Completion :=
  fun h final out => ∃ ctx, h.contexts.head? = some ctx ∧
    Iterations (step δ r ctx.lexical target stmt it kind labels w) .undefined h final out

theorem run_body :
    run δ (forInOfBody r target stmt it kind labels w) = body δ r target stmt it kind labels w := by
  funext h final out
  apply propext
  change Runs δ h (Program.bind currentContext fun ctx => Program.repeatFrom Value.undefined
    (iteration r ctx.lexical target stmt it kind labels w)) final out ↔ _
  rw [EnvironmentRecords.context_iff,body]
  refine exists_congr fun ctx => and_congr_right fun _ => ?_
  change run δ _ _ _ _ ↔ _
  simp only [LoopAudit.run_repeat,run_iteration]

def execution (δ : Dispatch) (r : Realm) (target : ForTarget) (expr : Evaluation)
    (stmt : Statement) (kind : IterationKind) (labels : List JSString) (w : Option AwaitOp) :
    Effect Completion :=
  followed (head δ r target.names expr kind) fun
    | none => success (.breakLoop none none)
    | some it => body δ r target stmt it kind labels (w <|> kind.awaitOp)

theorem run_loop :
    run δ (forInOf r target expr stmt kind labels w) =
      execution δ r target expr stmt kind labels w := by
  simp only [forInOf,Bind.bind,run_bind,run_head,execution]
  congr 1
  funext result
  cases result
  · exact run_done _
  · exact run_body

abbrev Trace (δ : Dispatch) (r : Realm) (outer : Option EnvId) (target : ForTarget)
    (stmt : Statement) (it : IteratorRecord) (kind : IterationKind)
    (labels : List JSString) (w : Option AwaitOp) :=
  Iterations (step δ r outer target stmt it kind labels w)

theorem exhausted (done : next δ r it kind h final (.ok none)) :
    Trace δ r outer target stmt it kind labels w prior h final (.ok (.normal (some prior))) :=
  .finish (.inl ⟨_,_,done,rfl,rfl⟩)

theorem failed_next (failed : next δ r it kind h final (.error err)) :
    Trace δ r outer target stmt it kind labels w prior h final (.error err) :=
  .failed (.inr ⟨_,failed,rfl⟩)

theorem web_exit (got : next δ r it kind h mid (.ok (some v))) (eval : Runs δ mid expr final res) :
    Trace δ r outer (.reference expr true) stmt it kind labels w prior h final
      (.error (.fault .referenceError)) :=
  .failed (.inl ⟨_,_,got,.inr ⟨_,⟨_,_,eval,rfl,rfl⟩,rfl⟩⟩)

theorem advance (got : next δ r it kind h mid (.ok (some v)))
    (ran : targetStep δ r outer target v stmt w mid last (.ok c)) (yes : Advances labels c)
    (rest : Trace δ r outer target stmt it kind labels w (c.value.getD prior) last final out) :
    Trace δ r outer target stmt it kind labels w prior h final out :=
  .more (.inl ⟨_,_,got,.inl ⟨_,_,ran,by simp only [yes,ite_true]; exact ⟨rfl,rfl⟩⟩⟩) rest

theorem exit (got : next δ r it kind h mid (.ok (some v)))
    (ran : targetStep δ r outer target v stmt w mid last (.ok c)) (no : ¬ Advances labels c)
    (closed : close δ r it kind (c.updateEmpty prior) last final out) :
    Trace δ r outer target stmt it kind labels w prior h final out := by
  cases out
  · exact .failed (.inl ⟨_,_,got,.inl ⟨_,_,ran,by
      simp only [no,ite_false]; exact .inr ⟨_,closed,rfl⟩⟩⟩)
  · exact .finish (.inl ⟨_,_,got,.inl ⟨_,_,ran,by
      simp only [no,ite_false]; exact .inl ⟨_,_,closed,rfl,rfl⟩⟩⟩)

end Ecma262.Runtime.ForOfAudit
