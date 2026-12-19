module

public import Ecma262.Runtime.PromiseCombinators
public import Ecma262.Runtime.ObjectGrouping.Base
public import Ecma262.Runtime.AsyncFromSyncAudit.Continuation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open ArgumentAudit (inspect run_inspect stepValue)
open ObjectGrouping (Drain collect run_collect)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Reply := IteratorRecord.Reply Value
abbrev Visitor (σ : Type) := σ → Value → Effect σ

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h f : Heap}
    {visit : Visitor σ} {finish : Effect Value} {s : σ}

/-- In each combinator the loop captures the actual record as well as
the result. Only a failed visit leaves an originally open iterator
open, and only a successful visit recurs. -/
def turn (δ : Dispatch) (r : Realm) (visit : Visitor σ) (finish : Effect Value)
    (a : IteratorRecord × σ) : Effect ((IteratorRecord × σ) ⊕ Reply) :=
  inspect (stepValue δ r a.1) fun
    | .error e => success (.inr (a.1.finish,.error e))
    | .ok none => inspect finish fun answer => success (.inr (a.1.finish,answer))
    | .ok (some v) => inspect (visit a.2 v) fun
      | .error e => success (.inr (a.1,.error e))
      | .ok next => success (.inl (a.1,next))

theorem loop_collect {p : σ → Value → Program σ} {endStep : Program Value}
    (visits : ∀ n v, run δ (p n v) = visit n v) (last : run δ endStep = finish) :
    run δ (PromiseCombinators.loop r it s p endStep) =
      collect (turn δ r visit finish) (it,s) := by
  unfold PromiseCombinators.loop
  apply run_collect
  rintro ⟨it,s⟩
  simp only [turn,Bind.bind,run_bind,ArgumentAudit.run_stepValue,ArgumentAudit.reply,
    ArgumentAudit.followed_inspect]
  apply congrArg (inspect _)
  funext result
  rcases result with e|(_|v)
  · exact run_done _
  · simp only [ArgumentAudit.record,pure,run_inspect,last,run_done]; rfl
  · simp only [ArgumentAudit.record,run_inspect,visits]
    apply congrArg (inspect _)
    funext ans
    cases ans <;> exact run_done _

/-- Each trace ends in precisely one iterator failure, exhaustion, or
failed visit. This also accounts for effects inflicted by a failing
completion at the end of collection. -/
inductive Trace (δ : Dispatch) (r : Realm) (it : IteratorRecord) (visit : Visitor σ)
    (finish : Effect Value) : Heap → σ → Heap → Reply → Prop where
  | failed {h f : Heap} {s : σ} (step : stepValue δ r it h f (.error e)) :
      Trace δ r it visit finish h s f (it.finish,.error e)
  | done {h m f : Heap} {s : σ} (step : stepValue δ r it h m (.ok none))
      (last : finish m f result) : Trace δ r it visit finish h s f (it.finish,result)
  | abrupt {h m f : Heap} {s : σ} (step : stepValue δ r it h m (.ok (some v)))
      (bad : visit s v m f (.error e)) : Trace δ r it visit finish h s f (it,.error e)
  | more {h m z f : Heap} {s : σ} (step : stepValue δ r it h m (.ok (some v)))
      (ok : visit s v m z (.ok next)) (tail : Trace δ r it visit finish z next f result) :
      Trace δ r it visit finish h s f result

def iteration (δ : Dispatch) (r : Realm) (it : IteratorRecord)
    (visit : Visitor σ) (finish : Effect Value) (s : σ) : Effect Reply :=
  fun h f out => ∃ result, out = .ok result ∧ Trace δ r it visit finish h s f result

private theorem backward {result : Reply} (t : Trace δ r it visit finish h s f result) :
    Drain (turn δ r visit finish) h (it,s) f (.ok result) := by
  induction t with
  | failed step => exact .done ⟨_,_,step,rfl,rfl⟩
  | done step last => exact .done ⟨_,_,step,_,_,last,rfl,rfl⟩
  | abrupt step bad => exact .done ⟨_,_,step,_,_,bad,rfl,rfl⟩
  | more step ok _ ih => exact .advance ⟨_,_,step,_,_,ok,rfl,rfl⟩ ih

private theorem forward {a : IteratorRecord × σ}
    (t : Drain (turn δ r visit finish) h a f out) :
    iteration δ r a.1 visit finish a.2 h f out := by
  induction t with
  | done step =>
    obtain ⟨_,e|(_|v),take,last⟩ := step
    · obtain ⟨rfl,eq⟩ := last; cases eq
      exact ⟨_,rfl,.failed take⟩
    · obtain ⟨_,_,endAct,rfl,eq⟩ := last; cases eq
      exact ⟨_,rfl,.done take endAct⟩
    · obtain ⟨_,err|next,act,rfl,eq⟩ := last <;> cases eq
      exact ⟨_,rfl,.abrupt take act⟩
  | failed step =>
    obtain ⟨_,e|(_|v),_,last⟩ := step
    · cases last.2
    · obtain ⟨_,_,_,_,eq⟩ := last; cases eq
    · obtain ⟨_,_|_,_,_,eq⟩ := last <;> cases eq
  | advance step _ ih =>
    obtain ⟨_,e|(_|v),take,last⟩ := step
    · cases last.2
    · obtain ⟨_,_,_,_,eq⟩ := last; cases eq
    · obtain ⟨_,err|next,act,rfl,eq⟩ := last <;> cases eq
      obtain ⟨_,eq,tail⟩ := ih
      exact ⟨_,eq,.more take act tail⟩

theorem run_loop {p : σ → Value → Program σ} {endStep : Program Value}
    (visits : ∀ n v, run δ (p n v) = visit n v) (last : run δ endStep = finish) :
    run δ (PromiseCombinators.loop r it s p endStep) =
      iteration δ r it visit finish s := by
  rw [loop_collect visits last]
  funext h f out
  apply propext
  exact ⟨fun t => forward t,by rintro ⟨result,rfl,t⟩; exact backward t⟩

theorem sync_open (act : ArgumentAudit.sync δ r items h f (.ok it)) : it.done = false := ArgumentAudit.sync_done_false items act

end Ecma262.Runtime.PromiseIteration
