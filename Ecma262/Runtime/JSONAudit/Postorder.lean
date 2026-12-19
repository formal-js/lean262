module

public import Ecma262.Runtime.JSONAudit.Reviver

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAudit.Postorder
open JSON JSON.Revive
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

abbrev Result := State ⊕ Value

inductive Decision where
  | answer (value : Value)
  | go (next : Operation)
  | descend (p : Continuation) (record : Option ParseRecord)

def child (p : Continuation) (record : Option ParseRecord) : Operation :=
  .visit p.holder p.name record

/-- An object fixes its key list at entry and an array fixes its length.
Each actual property Get stays in the recursive invocation so that it
observes all effects of the earlier callbacks. -/
def choose (env : Realm × ObjectId) : Operation → Program Decision
  | .deliver v => .done (.answer v)
  | .visit holder name record => do return .go (← visit env.1 holder name record)
  | .walk caller remaining => do
    match remaining with
    | .elements o i len records =>
      if i < len then
        let k ← indexName i
        return .descend ⟨caller,.elements o (i+1) len records,o,k⟩ records[i]?
    | .entries o (k :: ks) records =>
      return .descend ⟨caller,.entries o ks records,o,k⟩ (records.find? (fun recd => recd.name == k))
    | _ => pure ()
    let v ← call (.object env.2) (.object caller.holder)
      [.string caller.name,caller.value,.object caller.context]
    return .go (.deliver v)

/-- Post-order rules without an explicit call stack. A child runs until
completion before its value is used for deletion or definition. Any
abrupt completion skips the remaining properties and parent callback. -/
inductive Eval (δ : Dispatch) (env : Realm × ObjectId) : Heap → Operation → Heap → Outcome Value → Prop
  | error (fail : Runs δ h (choose env a) h' (.error err)) : Eval δ env h a h' (.error err)
  | answer (stop : Runs δ h (choose env a) h' (.ok (.answer v))) : Eval δ env h a h' (.ok v)
  | go (step : Runs δ h (choose env a) mid (.ok (.go b))) (next : Eval δ env mid b h' out) :
      Eval δ env h a h' out
  | childError (step : Runs δ h (choose env a) mid (.ok (.descend p record)))
      (call : Eval δ env mid (child p record) h' (.error e)) : Eval δ env h a h' (.error e)
  | writeError (step : Runs δ h (choose env a) mid (.ok (.descend p record)))
      (call : Eval δ env mid (child p record) childHeap (.ok v))
      (fail : Runs δ childHeap (applyResult p.holder p.name v) h' (.error e)) :
      Eval δ env h a h' (.error e)
  | descend (step : Runs δ h (choose env a) mid (.ok (.descend p record)))
      (call : Eval δ env mid (child p record) childHeap (.ok v))
      (add : Runs δ childHeap (applyResult p.holder p.name v) nextHeap (.ok ()))
      (next : Eval δ env nextHeap (.walk p.caller p.remaining) h' out) :
      Eval δ env h a h' out


def dispatch (stack : List Continuation) : Decision → Program Result
  | .answer v =>
    match stack with
    | [] => .done (.inr v)
    | p :: rest => do
      applyResult p.holder p.name v
      return .inl (.walk p.caller p.remaining,rest)
  | .go b => .done (.inl (b,stack))
  | .descend p record => .done (.inl (child p record,p::stack))

theorem transition_eq (env : Realm × ObjectId) (op : Operation) (stack : List Continuation) :
    transition env.1 env.2 (op,stack) = Program.bind (choose env op) (dispatch stack) := by
  cases op with
  | deliver => rfl
  | visit =>
    simp only [transition,choose,Bind.bind,Program.bind_assoc]
    rfl
  | walk caller remaining =>
    cases remaining with
    | elements o i len records =>
      by_cases smaller : i < len <;>
        simp only [transition,choose,smaller,ite_true,ite_false,Bind.bind,Program.bind_assoc] <;> rfl
    | entries o names records =>
      cases names <;> simp only [transition,choose,Bind.bind,Program.bind_assoc] <;> rfl
    | leaf => simp only [transition,choose,Bind.bind,Program.bind_assoc]; rfl

/- One loop step with an arbitrary postcondition for a further transition. -/
abbrev Post := Heap → State → Heap → Outcome Value → Prop

inductive Step (δ : Dispatch) (post : Post) : Heap → Program Result → Heap → Outcome Value → Prop
  | stop (endRun : Runs δ h cmd h' (.ok (.inr v))) : Step δ post h cmd h' (.ok v)
  | abrupt (fail : Runs δ h cmd h' (.error err)) : Step δ post h cmd h' (.error err)
  | more (run : Runs δ h cmd mid (.ok (.inl m))) (tail : post mid m h' out) :
      Step δ post h cmd h' out

variable {δ : Dispatch} {env : Realm × ObjectId} {h h' : Heap} {post : Post} {out : Outcome Value}

theorem step_bind {cmd : Program α} {k : α → Program Result} :
    Step δ post h (Program.bind cmd k) h' out ↔
      (∃ mid v, Runs δ h cmd mid (.ok v) ∧ Step δ post mid (k v) h' out) ∨
      (∃ e, Runs δ h cmd h' (.error e) ∧ out = .error e) := by
  constructor
  · intro s
    cases s with
    | stop endRun =>
      obtain ⟨_,_,first,last⟩ := Records.bind_ok.mp endRun
      exact .inl ⟨_,_,first,.stop last⟩
    | abrupt fail =>
      rcases Conventions.question_iff.mp fail with ⟨_,_,first,last⟩ | failure
      · exact .inl ⟨_,_,first,.abrupt last⟩
      · obtain ⟨_,bad,eq⟩ := failure; cases eq; exact .inr ⟨_,bad,rfl⟩
    | more run tail =>
      obtain ⟨_,_,first,last⟩ := Records.bind_ok.mp run
      exact .inl ⟨_,_,first,.more last tail⟩
  · rintro (⟨_,_,first,step⟩ | ⟨_,fail,rfl⟩)
    · cases step with
      | stop endRun => exact .stop (.bind_normal first endRun)
      | abrupt fail => exact .abrupt (.bind_normal first fail)
      | more run tail => exact .more (.bind_normal first run) tail
    · exact .abrupt (.bind_abrupt fail)

theorem step_next {m : State} : Step δ post h (.done (.inl m)) h' out ↔ post h m h' out := by
  constructor
  · intro s
    cases s with
    | stop run | abrupt run => cases run
    | more run tail => cases run; exact tail
  · exact .more .done

def Loop (δ : Dispatch) (env : Realm × ObjectId) : Post :=
  fun h m h' out => Repeats δ h m (transition env.1 env.2) h' out

theorem loop_iff {a : Operation} {stack : List Continuation} :
    Loop δ env h (a,stack) h' out ↔
    Step δ (Loop δ env) h (Program.bind (choose env a) (dispatch stack)) h' out := by
  rw [← transition_eq]
  constructor
  · intro loop
    cases loop with
    | stop run => exact .stop run
    | abrupt run => exact .abrupt run
    | more run tail => exact .more run tail
  · intro s
    cases s with
    | stop run => exact .stop run
    | abrupt run => exact .abrupt run
    | more run tail => exact .more run tail

def Returns (δ : Dispatch) (env : Realm × ObjectId) (stack : List Continuation) (h : Heap) (out : Outcome Value)
    (h' : Heap) (final : Outcome Value) : Prop :=
  match out with
  | .ok v => Step δ (Loop δ env) h (dispatch stack (.answer v)) h' final
  | .error e => h' = h ∧ final = .error e

theorem Eval.toLoop (ev : Eval δ env h a h' out) (stack : List Continuation)
    (cont : Returns δ env stack h' out last final) :
    Loop δ env h (a,stack) last final := by
  induction ev generalizing stack with
  | error fail =>
    obtain ⟨rfl,rfl⟩ := cont
    exact loop_iff.mpr (step_bind.mpr (.inr ⟨_,fail,rfl⟩))
  | answer stop => exact loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,stop,cont⟩))
  | go step _ ih =>
    exact loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,step,step_next.mpr (ih _ cont)⟩))
  | childError step _ ih =>
    obtain ⟨rfl,rfl⟩ := cont
    exact loop_iff.mpr (step_bind.mpr (.inl
      ⟨_,_,step,step_next.mpr (ih _ ⟨rfl,rfl⟩)⟩))
  | writeError step _ fail ih =>
    obtain ⟨rfl,rfl⟩ := cont
    refine loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,step,step_next.mpr (ih _ ?_)⟩))
    exact step_bind.mpr (.inr ⟨_,fail,rfl⟩)
  | descend step _ add _ ih childNext =>
    refine loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,step,step_next.mpr (ih _ ?_)⟩))
    exact step_bind.mpr (.inl ⟨_,_,add,step_next.mpr (childNext _ cont)⟩)


/-- The mathematical meaning of a list of callers. Either a returned
child result is applied to its property and the parent continues, or an abrupt
completion propagates immediately through all callers. -/
inductive Resume (δ : Dispatch) (env : Realm × ObjectId) :
    Heap → List Continuation → Outcome Value → Heap → Outcome Value → Prop
  | stop : Resume δ env x [] (.ok v) x (.ok v)
  | propagate : Resume δ env x stack (.error e) x (.error e)
  | fail (bad : Runs δ x (applyResult p.holder p.name v) y (.error e)) :
      Resume δ env x (p::stack) (.ok v) y (.error e)
  | more (add : Runs δ x (applyResult p.holder p.name v) y (.ok ()))
      (next : Eval δ env y (.walk p.caller p.remaining) z answer)
      (tail : Resume δ env z stack answer last final) :
      Resume δ env x (p::stack) (.ok v) last final

def Whole (δ : Dispatch) (env : Realm × ObjectId) : Post :=
  fun x m y result => ∃ mid ans, Eval δ env x m.1 mid ans ∧ Resume δ env mid m.2 ans y result

theorem recover {m : State} (step : Step δ (Whole δ env) h (transition env.1 env.2 m) h' out) :
    Whole δ env h m h' out := by
  obtain ⟨a,stack⟩ := m
  rw [transition_eq,step_bind] at step
  rcases step with ⟨mid,d,first,second⟩ | ⟨_,bad,rfl⟩
  · cases d with
    | answer v =>
      refine ⟨mid,.ok v,.answer first,?_⟩
      cases stack with
      | nil =>
        cases second with
        | stop run => cases run; exact .stop
        | abrupt run | more run => cases run
      | cons p rest =>
        rcases step_bind.mp second with ⟨_,_,add,tail⟩ | ⟨_,bad,rfl⟩
        · obtain ⟨_,_,next,finish⟩ := step_next.mp tail
          exact .more add next finish
        · exact .fail bad
    | go b =>
      obtain ⟨_,_,next,tail⟩ := step_next.mp second
      exact ⟨_,_,.go first next,tail⟩
    | descend p record =>
      obtain ⟨childHeap,answer,call,tail⟩ := step_next.mp second
      change Resume δ env childHeap (p :: stack) answer h' out at tail
      cases tail with
      | propagate => exact ⟨_,_,.childError first call,.propagate⟩
      | fail bad => exact ⟨_,_,.writeError first call bad,.propagate⟩
      | more add next finish => exact ⟨_,_,.descend first call add next,finish⟩
  · exact ⟨_,_,.error bad,.propagate⟩

theorem loop_to_whole (loop : Loop δ env h m h' out) : Whole δ env h m h' out :=
  Ecma262.Runtime.Repeats.iterate (Whole δ env) (fun run => recover (.stop run)) (fun run => recover (.abrupt run))
    (fun run ih => recover (.more run ih)) loop

/-- No bound on nesting depth, number of getter effects, or callbacks.
Both directions include abrupt completions and their exact final heaps. -/
theorem run_iff {a : Operation} :
    Runs δ h (Program.repeatFrom (a,[]) (transition env.1 env.2)) h' out ↔ Eval δ env h a h' out := by
  rw [Conventions.repeat_iff]
  constructor
  · intro loop
    obtain ⟨mid,answer,part,tail⟩ := loop_to_whole loop
    change Resume δ env mid [] answer h' out at tail
    cases tail <;> exact part
  · intro ev
    apply ev.toLoop []
    cases out with
    | ok => exact Step.stop .done
    | error => exact ⟨rfl,rfl⟩


theorem internalize_iff :
    Runs δ h (internalizeJSONProperty r holder name fn record) h' out ↔
      Eval δ (r,fn) h (.visit holder name record) h' out :=
  run_iff (env := (r,fn))

end Ecma262.Runtime.JSONAudit.Postorder
