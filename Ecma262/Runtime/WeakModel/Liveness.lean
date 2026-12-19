module

public import Ecma262.Runtime.WeakModel.Identity

@[expose] public section

namespace Ecma262.Runtime.WeakModel.Query
open WeakProcessing

/-- One synchronous residual computation with its result delivered
to its caller. Other agents may have kept identities, possibly with
different local names, but have no remaining actions in this model. -/
structure Site where
  names : Names
  dispatch : Nat → Dispatch
  agent : Nat
  realm : Realm

abbrev State := Option Query
abbrev Trace := FutureTrace State

def Site.operation (s : Site) (q : Query) (out : Outcome Value) : Transition State :=
  ⟨s.agent,q.action s.realm,(fun result => q.resume result),out⟩

def Site.code (s : Site) (start : State) : Continuation State where
  names := s.names
  dispatch := s.dispatch
  current := start
  next := fun cur agent action resume =>
    ∃ q, cur = some q ∧ agent = s.agent ∧ action = q.action s.realm ∧
      resume = (fun result => q.resume result)
  environment := fun _ _ _ _ => False
  observable := fun t i _ => t.control (i+1) = none
  admits := fun t => ∃ n, t.control n = none

def Site.change (s : Site) (w : World) (h : Heap) : World :=
  fun i => if i = s.agent then h else w i

variable {s : Site} {w : World} {xs : Targets} {t : Trace}
  {q : Query} {cur : State} {f : Heap} {out : Outcome Value} {seen : List Value}

theorem Site.at_change (s : Site) (w : World) (h : Heap) : s.change w h s.agent = h :=
  ite_eq_left rfl

/-- Each derivation has the genuine computed answer. This includes
abrupt completions and unmasked additions to the kept list. -/
theorem step_at (future : Hypothetical (s.code cur) w xs t) {n op}
    (atN : t.action n = some op) :
    ∃ q, t.control n = some q ∧ op = s.operation q op.result ∧
      t.control (n+1) = q.resume op.result ∧
      q.answer (s.names.targets s.agent xs) (t.heaps n s.agent) =
        some (t.heaps (n+1) s.agent,op.result) := by
  have step := future.steps n
  unfold Advances at step
  rw [atN] at step
  obtain ⟨⟨q,whereAt,agent,body,k⟩,advance,_,run⟩ := step
  obtain ⟨a,action,resume,result⟩ := op
  dsimp only at agent body k advance run
  subst a action resume
  exact ⟨q,whereAt,rfl,advance,(step_iff q (oblivious_compatible _ _)).mp run⟩

/-- The terminal action is the only one delivered to the observer. -/
def Delivered (s : Site) (t : Trace) (f : Heap) (out : Outcome Value) (seen : List Value) :=
  ∃ n q, t.action n = some (s.operation q out) ∧ t.control (n+1) = none ∧
    t.heaps (n+1) s.agent = f ∧ q.used out = seen

def push (cur : State) (w : World) (op : Transition State) (t : Trace) : Trace where
  control | 0 => cur | i+1 => t.control i
  heaps | 0 => w | i+1 => t.heaps i
  action | 0 => some op | i+1 => t.action i

theorem prepend (hit : q.answer (s.names.targets s.agent xs) (w s.agent) = some (f,out))
    (tail : Hypothetical (s.code (q.resume out)) (s.change w f) xs t) :
    Hypothetical (s.code (some q)) w xs (push (some q) w (s.operation q out) t) where
  start := rfl
  same := rfl
  steps := by
    intro n
    cases n with
    | zero =>
      refine ⟨⟨q,rfl,rfl,rfl,rfl⟩,tail.start,?_,?_⟩
      · intro b ne
        change t.heaps 0 b = w b
        rw [tail.same]
        exact ite_eq_right ne
      · apply (step_iff q (oblivious_compatible _ _)).mpr
        change _ = some (t.heaps 0 s.agent,out)
        rw [tail.same,Site.at_change]
        exact hit
    | succ n => exact tail.steps n
  admissible := by
    obtain ⟨n,done⟩ := tail.admissible
    exact ⟨n+1,done⟩

def stopped (w : World) : Trace := ⟨fun _ => none,fun _ => w,fun _ => none⟩

theorem idle (done : q.resume out = none) :
    Hypothetical (s.code (q.resume out)) w xs (stopped w) :=
  ⟨done.symm,rfl,fun _ => .inl ⟨rfl,rfl⟩,0,rfl⟩

theorem produce (eval : q.evaluate (s.names.targets s.agent xs) (w s.agent) = some (f,out,seen)) :
    ∃ t, Hypothetical (s.code (some q)) w xs t ∧ Delivered s t f out seen := by
  induction q generalizing w with
  | quiet =>
    change some (_,_,_) = some (f,out,seen) at eval
    cases eval
    refine ⟨_,prepend (q := .quiet) (f := w s.agent) (out := .ok .undefined) rfl
      (idle rfl),0,.quiet,rfl,rfl,?_,rfl⟩
    exact s.at_change _ _
  | equal x y =>
    rw [evaluate] at eval
    cases eval
    refine ⟨_,prepend (q := .equal x y) (f := w s.agent)
      (out := .ok (.boolean (x.isStrictlyEqual y))) rfl (idle rfl),0,.equal x y,rfl,rfl,?_,rfl⟩
    exact s.at_change _ _
  | get recv k =>
    rw [evaluate] at eval
    obtain ⟨⟨m,result⟩,hit,eq⟩ := Option.map_eq_some_iff.mp eval
    cases eq
    refine ⟨_,prepend (q := .get recv k) (f := f) (out := out) hit
      (idle rfl),0,.get recv k,rfl,rfl,?_,rfl⟩
    exact s.at_change _ _
  | deref recv next ih =>
    rw [evaluate] at eval
    obtain ⟨⟨m,ans⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp eval
    cases ans with
    | error e =>
      cases rest
      refine ⟨_,prepend (q := .deref recv next) (f := f) (out := .error e) hit
        (idle rfl),0,.deref recv next,rfl,rfl,?_,rfl⟩
      exact s.at_change _ _
    | ok v =>
      obtain ⟨t,tail,i,last,atLast,endAt,final,used⟩ :=
        ih v (w := s.change w m) (by rw [Site.at_change]; exact rest)
      exact ⟨_,prepend (q := .deref recv next) (f := m) (out := .ok v) hit tail,
        i+1,last,atLast,endAt,final,used⟩

/-- Work backwards over the finite prefix ending with the delivered
action. Stuttering steps are unrestricted. A control which has already
terminated cannot be followed by another action. -/
theorem recover_at (future : Hypothetical (s.code cur) w xs t) {n last}
    (atN : t.action n = some (s.operation last out)) (endAt : t.control (n+1) = none)
    (i : Nat) (before : i ≤ n) :
    ∃ q, t.control i = some q ∧
      q.evaluate (s.names.targets s.agent xs) (t.heaps i s.agent) =
        some (t.heaps (n+1) s.agent,out,last.used out) := by
  induction diff : n - i generalizing i with
  | zero =>
    have eq : i = n := by omega
    subst i
    obtain ⟨q,control,actual,ended,answer⟩ := step_at future atN
    refine ⟨q,control,?_⟩
    change t.control (n+1) = q.resume out at ended
    rw [unfold_eval (out := out) _ answer,←ended,endAt]
    have same := congrArg Transition.action actual
    change last.action s.realm = q.action s.realm at same
    have eq : q.used out = last.used out := by
      cases last <;> cases q <;> unfold action at same <;> cases same <;> rfl
    rw [eq]
  | succ k ih =>
    obtain ⟨next,ctrl,rest⟩ := ih (i+1) (by omega) (by omega)
    cases atI : t.action i with
    | none =>
      have step := future.steps i
      unfold Advances at step
      rw [atI] at step
      obtain ⟨same,heaps⟩ := step.resolve_right (fun no => no)
      exact ⟨next,same.symm.trans ctrl,by rwa [←heaps]⟩
    | some op =>
      obtain ⟨q,control,_,advance,answer⟩ := step_at future atI
      exact ⟨q,control,by rw [unfold_eval _ answer,←advance,ctrl]; exact rest⟩

theorem recover (future : Hypothetical (s.code (some q)) w xs t)
    (delivered : Delivered s t f out seen) :
    q.evaluate (s.names.targets s.agent xs) (w s.agent) = some (f,out,seen) := by
  obtain ⟨n,last,atN,endAt,rfl,rfl⟩ := delivered
  obtain ⟨q',ctrl,eval⟩ := recover_at future atN endAt 0 (Nat.zero_le _)
  have start : t.control 0 = some q := future.start
  rw [start] at ctrl
  cases ctrl
  rwa [future.same] at eval

/-- The delivered results, including abrupt completions, are exactly
those of the uninstrumented runtime algorithms under the same mask.
There are no assumed validity or identity-oracle hypotheses. -/
theorem delivers_iff :
    (∃ t seen, Hypothetical (s.code (some q)) w xs t ∧ Delivered s t f out seen) ↔
      Runs (obliviousDispatch (s.dispatch s.agent) (s.names.targets s.agent xs)) (w s.agent)
        (q.program s.realm (s.names.targets s.agent xs)) f out := by
  rw [program_iff _ (oblivious_compatible _ _)]
  constructor
  · rintro ⟨t,seen,future,given⟩
    exact ⟨seen,recover future given⟩
  · rintro ⟨seen,eval⟩
    obtain ⟨t,future,given⟩ := produce eval
    exact ⟨t,seen,future,given⟩

theorem observes_iff {global : Value} :
    (∃ t, Hypothetical (s.code (some q)) w xs t ∧ observes (s.code (some q)) t global) ↔
    ∃ f out seen, q.evaluate (s.names.targets s.agent xs) (w s.agent) = some (f,out,seen) ∧
      ∃ v ∈ seen, s.names.name s.agent v = global := by
  constructor
  · rintro ⟨t,future,n,op,v,atN,used,delivered,eq⟩
    obtain ⟨last,_,actual,_,_⟩ := step_at future atN
    rw [actual] at atN used eq
    have delivery : Delivered s t (t.heaps (n+1) s.agent) op.result (last.used op.result) :=
      ⟨n,last,atN,delivered,rfl,rfl⟩
    exact ⟨_,_,_,recover future delivery,v,(action_uses _ _).mp used,eq⟩
  · rintro ⟨f,out,seen,eval,v,mem,eq⟩
    obtain ⟨t,future,n,last,atN,delivered,_,rfl⟩ := produce eval
    exact ⟨t,future,n,_,v,atN,(action_uses _ _).mpr mem,delivered,eq⟩

/-- Exact test for the second disjunct of liveness in this residual
language. The first disjunct must still account for *all* agents. -/
def seenAny (s : Site) (w : World) (q : Query) (xs : Targets) : Bool :=
  (q.evaluate (s.names.targets s.agent xs) (w s.agent)).any fun result =>
    result.2.2.any fun v => xs.contains (s.names.name s.agent v)

theorem live_iff :
    Live (s.code (some q)) w xs ↔
    (∃ a v, s.names.name a v ∈ xs ∧ v ∈ (w a).keptAlive) ∨ seenAny s w q xs = true := by
  have seen : seenAny s w q xs = true ↔
      ∃ f out seen, q.evaluate (s.names.targets s.agent xs) (w s.agent) = some (f,out,seen) ∧
        ∃ v ∈ seen, s.names.name s.agent v ∈ xs := by
    simp [seenAny,Option.any_eq_true,Prod.exists]
  rw [seen]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨t,future,global,mem,obs⟩
    obtain ⟨f,out,seen,eval,v,inSeen,rfl⟩ := observes_iff.mp ⟨t,future,obs⟩
    exact ⟨f,out,seen,eval,v,inSeen,mem⟩
  · rintro ⟨f,out,seen,eval,v,inSeen,mem⟩
    obtain ⟨t,future,obs⟩ := observes_iff (global := s.names.name s.agent v) |>.mpr
      ⟨f,out,seen,eval,v,inSeen,rfl⟩
    exact ⟨t,future,_,mem,obs⟩

theorem strict_left (s : Site) (w : World) (x y : Value) :
    IndividuallyLive (s.code (some (.equal x y))) w (s.names.name s.agent x) := by
  intro xs _ mem
  exact live_iff.mpr (.inr (by simp [seenAny,evaluate,mem]))

theorem strict_right (s : Site) (w : World) (x y : Value) :
    IndividuallyLive (s.code (some (.equal x y))) w (s.names.name s.agent y) := by
  intro xs _ mem
  exact live_iff.mpr (.inr (by simp [seenAny,evaluate,mem]))

theorem map_key (key : Value) {o : ObjectId} {c : Cell} {entries : Collections.MapData}
    (found : (w s.agent).objects o = some c) (data : c.mapData = some entries) :
    IndividuallyLive (s.code (some (.get (.object o) key))) w (s.names.name s.agent key) := by
  intro xs _ mem
  exact live_iff.mpr (.inr (by simp [seenAny,evaluate,lookup,found,data,mapResult,used,mem]))

end Ecma262.Runtime.WeakModel.Query
