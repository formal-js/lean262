module

public import Ecma262.Runtime.JSONStringProof.Replacer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSON.Recursion

abbrev Text := Option JSString
abbrev Result := Machine ⊕ Text

/- One invocation can return, move on to its next local operation, or
make a recursive call for a member. No continuation stack occurs in
the recursive evaluation rules. -/
inductive Decision where
  | answer (value : Text)
  | go (next : Action)
  | descend (p : Pending)

def child (p : Pending) := Action.visit p.parent.state p.name p.parent.owner

def choose (r : Realm) : Action → Program Decision
  | .deliver value => .done (.answer value)
  | .visit state k holder => do return .go (← visitProperty r state k holder)
  | .next f => do
    match f.remaining with
    | .object (k :: ks) =>
      return .descend ⟨{f with remaining := .object ks},k⟩
    | .array i len =>
      if i < len then
        let .str k ← indexKey i | required none
        return .descend ⟨{f with remaining := .array (i+1) len},k⟩
    | .object [] => pure ()
    return .go (.deliver (some (← buildString (frameUnits f))))

inductive Eval (δ : Dispatch) (r : Realm) : Heap → Action → Heap → Outcome Text → Prop
  | error (fail : Runs δ h (choose r a) h' (.error err)) : Eval δ r h a h' (.error err)
  | answer (stop : Runs δ h (choose r a) h' (.ok (.answer v))) : Eval δ r h a h' (.ok v)
  | go (step : Runs δ h (choose r a) mid (.ok (.go b))) (next : Eval δ r mid b h' out) :
      Eval δ r h a h' out
  | childError (step : Runs δ h (choose r a) mid (.ok (.descend p)))
      (call : Eval δ r mid (child p) h' (.error e)) : Eval δ r h a h' (.error e)
  | appendError (step : Runs δ h (choose r a) mid (.ok (.descend p)))
      (call : Eval δ r mid (child p) childHeap (.ok v))
      (fail : Runs δ childHeap (appendMember p.parent p.name v) h' (.error e)) :
      Eval δ r h a h' (.error e)
  | descend (step : Runs δ h (choose r a) mid (.ok (.descend p)))
      (call : Eval δ r mid (child p) childHeap (.ok v))
      (add : Runs δ childHeap (appendMember p.parent p.name v) nextHeap (.ok frame))
      (next : Eval δ r nextHeap (.next frame) h' out) :
      Eval δ r h a h' out

def dispatch (stack : List Pending) : Decision → Program Result
  | .answer value =>
    match stack with
    | [] => .done (.inr value)
    | p :: tail => do return .inl (.next (← appendMember p.parent p.name value),tail)
  | .go b => .done (.inl (b,stack))
  | .descend p => .done (.inl (child p,p :: stack))

/-- The runtime transition is the local decision followed by continuation
handling. In particular the index conversion has no failing symbol branch:
indexKey constructs a string key on every normal completion. -/
theorem advance_eq (r : Realm) (a : Action) (stack : List Pending) :
    advance r (a,stack) = Program.bind (choose r a) (dispatch stack) := by
  cases a with
  | deliver v => rfl
  | visit s k o =>
    change Program.bind (visitProperty r s k o) _ = Program.bind (Program.bind (visitProperty r s k o) _) _
    rw [Program.bind_assoc]
    rfl
  | next f =>
    simp only [advance,choose]
    cases f.remaining with
    | object ks =>
      cases ks <;> simp only [
        show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc] <;> rfl
    | array i n =>
      by_cases h : i < n
      · simp only [h,ite_true,indexKey,
          show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
        rfl
      · simp only [h,ite_false,
          show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
        rfl

/- One loop step with an arbitrary postcondition for a further transition. -/
abbrev Post := Heap → Machine → Heap → Outcome Text → Prop

inductive Step (δ : Dispatch) (post : Post) : Heap → Program Result → Heap → Outcome Text → Prop
  | stop (endRun : Runs δ h cmd h' (.ok (.inr v))) : Step δ post h cmd h' (.ok v)
  | abrupt (fail : Runs δ h cmd h' (.error err)) : Step δ post h cmd h' (.error err)
  | more (run : Runs δ h cmd mid (.ok (.inl m))) (tail : post mid m h' out) :
      Step δ post h cmd h' out

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {post : Post} {out : Outcome Text}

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

theorem step_next {m : Machine} : Step δ post h (.done (.inl m)) h' out ↔ post h m h' out := by
  constructor
  · intro s
    cases s with
    | stop run | abrupt run => cases run
    | more run tail => cases run; exact tail
  · exact .more .done

def Loop (δ : Dispatch) (r : Realm) : Post :=
  fun h m h' out => Repeats δ h m (advance r) h' out

theorem loop_iff {a : Action} {stack : List Pending} :
    Loop δ r h (a,stack) h' out ↔
    Step δ (Loop δ r) h (Program.bind (choose r a) (dispatch stack)) h' out := by
  rw [← advance_eq]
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

def Returns (δ : Dispatch) (r : Realm) (stack : List Pending) (h : Heap) (out : Outcome Text)
    (h' : Heap) (final : Outcome Text) : Prop :=
  match out with
  | .ok v => Step δ (Loop δ r) h (dispatch stack (.answer v)) h' final
  | .error e => h' = h ∧ final = .error e

theorem Eval.toLoop (ev : Eval δ r h a h' out) (stack : List Pending)
    (cont : Returns δ r stack h' out last final) :
    Loop δ r h (a,stack) last final := by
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
  | appendError step _ fail ih =>
    obtain ⟨rfl,rfl⟩ := cont
    refine loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,step,step_next.mpr (ih _ ?_)⟩))
    exact step_bind.mpr (.inr ⟨_,fail,rfl⟩)
  | descend step _ add _ ih childNext =>
    refine loop_iff.mpr (step_bind.mpr (.inl ⟨_,_,step,step_next.mpr (ih _ ?_)⟩))
    exact step_bind.mpr (.inl ⟨_,_,add,step_next.mpr (childNext _ cont)⟩)


/-- The mathematical meaning of a list of callers. Either a returned
child result is appended and the parent continues, or an abrupt
completion propagates immediately through all callers. -/
inductive Resume (δ : Dispatch) (r : Realm) :
    Heap → List Pending → Outcome Text → Heap → Outcome Text → Prop
  | stop : Resume δ r x [] (.ok v) x (.ok v)
  | propagate : Resume δ r x stack (.error e) x (.error e)
  | fail (bad : Runs δ x (appendMember p.parent p.name v) y (.error e)) :
      Resume δ r x (p::stack) (.ok v) y (.error e)
  | more (add : Runs δ x (appendMember p.parent p.name v) y (.ok f))
      (next : Eval δ r y (.next f) z answer)
      (tail : Resume δ r z stack answer last final) :
      Resume δ r x (p::stack) (.ok v) last final

def Whole (δ : Dispatch) (r : Realm) : Post :=
  fun x m y result => ∃ mid ans, Eval δ r x m.1 mid ans ∧ Resume δ r mid m.2 ans y result

theorem recover {m : Machine} (step : Step δ (Whole δ r) h (advance r m) h' out) :
    Whole δ r h m h' out := by
  obtain ⟨a,stack⟩ := m
  rw [advance_eq,step_bind] at step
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
    | descend p =>
      obtain ⟨childHeap,answer,call,tail⟩ := step_next.mp second
      change Resume δ r childHeap (p :: stack) answer h' out at tail
      cases tail with
      | propagate => exact ⟨_,_,.childError first call,.propagate⟩
      | fail bad => exact ⟨_,_,.appendError first call bad,.propagate⟩
      | more add next finish => exact ⟨_,_,.descend first call add next,finish⟩
  · exact ⟨_,_,.error bad,.propagate⟩

theorem loop_to_whole (loop : Loop δ r h m h' out) : Whole δ r h m h' out :=
  Ecma262.Runtime.Repeats.iterate (Whole δ r) (fun run => recover (.stop run)) (fun run => recover (.abrupt run))
    (fun run ih => recover (.more run ih)) loop

/-- No bound on nesting depth, number of getter effects, or callbacks.
Both directions include abrupt completions and their exact final heaps. -/
theorem run_iff {a : Action} :
    Runs δ h (run r a) h' out ↔ Eval δ r h a h' out := by
  rw [run,Conventions.repeat_iff]
  constructor
  · intro loop
    obtain ⟨mid,answer,part,tail⟩ := loop_to_whole loop
    change Resume δ r mid [] answer h' out at tail
    cases tail <;> exact part
  · intro ev
    apply ev.toLoop []
    cases out with
    | ok => exact Step.stop .done
    | error => exact ⟨rfl,rfl⟩

end Ecma262.Runtime.JSON.Recursion
