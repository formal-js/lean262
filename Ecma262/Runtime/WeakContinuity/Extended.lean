module

public import Ecma262.Runtime.WeakContinuity

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity.Extended
open WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}
    {s m : State} {es : List Event} {o : ObjectId} {v : Value} {slot : Option Value}

/-- There is a recording for every real run. The one selected here may
include cleanup, resets, or writes that violate read consistency. The
projected state is still exact, even in those cases. -/
theorem history (run : Runs δ h p f out) :
    ∃ es, Recording.Runs @emit δ h p f out es ∧
      es.foldl (applyEvent δ) (view h) = view f := by
  obtain ⟨es,logged⟩ := Recording.record @emit run
  exact ⟨es,logged,(replay logged).exact⟩

theorem work (run : Runs δ h p f out)
    (checked : ∀ events, Recording.Runs @emit δ h p f out events → Authorized events) :
    Work δ h p f out := by
  obtain ⟨events,logged⟩ := Recording.record @emit run
  exact .nested logged (checked events logged)

/-- The existential form permits distinct choices of callbacks,
allocations and re-entrant execution. A single derivation witnesses all
the leaves, the result, and the final heap. -/
theorem work_of_log (logged : Recording.Runs @emit δ h p f out es) (ok : Authorized es) :
    Work δ h p f out ∧ Frame h f ∧ f.keptAlive = h.keptAlive ++ es.filterMap (addition δ) :=
  ⟨.nested logged ok,preserved logged ok,kept logged (fun mem => ok _ mem)⟩

def present (s : State) (o : ObjectId) (P : Cell → Prop) :=
  ∃ c, s.objects o = some c ∧ P c

/-- Exact diagnostic, with no authorization premise. If a predicate
initially held at a live object and became false during a raw run, a
whole-cell update of that exact object lost it. Fresh allocations
cannot be responsible. -/
theorem Replay.loss {P : Cell → Prop} (path : Replay δ s es m)
    (live : present s o P) (missing : ¬present m o P) :
    ∃ before after, Event.replace o (some before) after ∈ es ∧ P before ∧ ¬P after := by
  induction path with
  | nil => exact False.elim (missing live)
  | @cons start e rest _ ok _ ih =>
    by_cases next : present (applyEvent δ start e) o P
    · obtain ⟨a,b,mem,pa,pb⟩ := ih next missing
      exact ⟨a,b,List.mem_cons_of_mem _ mem,pa,pb⟩
    cases e with
    | replace id old new =>
      obtain ⟨a,atObj,pa⟩ := live
      by_cases eq : o = id
      · subst id
        change start.objects o = old at ok
        subst old
        rw [atObj]
        exact ⟨a,new,.head _,pa,fun pn => next ⟨new,ite_eq_left rfl,pn⟩⟩
      exact False.elim (next ⟨a,(ite_eq_right eq).trans atObj,pa⟩)
    | _ => exact False.elim (next live)

theorem loss (logged : Recording.Runs @emit δ h p f out es)
    (live : Slot h o slot) (missing : ¬Slot f o slot) :
    ∃ before after, Event.replace o (some before) after ∈ es ∧
      before.weakRefTarget = some slot ∧ after.weakRefTarget ≠ some slot ∧
      ¬Edit before after := by
  obtain ⟨before,after,mem,old,changed⟩ :=
    (replay logged).loss (P := fun c => c.weakRefTarget = some slot) (o := o) live missing
  refine ⟨before,after,mem,old,changed,?_⟩
  intro edit
  cases edit with
  | properties | registry => exact changed old
  | other unbranded => rw [unbranded] at old; contradiction

/-- The identity read at a successful dereference survives throughout
arbitrary nesting, including any host activity, until a reset. The
event's concrete command result is part of the log. -/
theorem still_kept (logged : Recording.Runs @emit δ h p f out es)
    (noReset : Event.clear ∉ es) (read : Event.read v (.ok v) ∈ es)
    (defined : v ≠ .undefined) : v ∈ f.keptAlive := by
  have answer := Except.ok.inj ((replay logged).answer read)
  have visible : δ.maskedTarget v = false := by
    cases masked : δ.maskedTarget v
    · rfl
    simp only [Dispatch.derefResult,masked,ite_true] at answer
    contradiction
  rw [kept logged noReset]
  exact List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨_,read,by simp [addition,visible]⟩)

/-- A successful record of any non-undefined return value reveals
the actual target. This also rules out any such read of a masked target. -/
theorem visible (logged : Recording.Runs @emit δ h p f out es)
    (read : Event.read v (.ok u) ∈ es) (defined : u ≠ .undefined) :
    u = v ∧ δ.maskedTarget v = false := by
  have answer := Except.ok.inj ((replay logged).answer read)
  cases masked : δ.maskedTarget v <;>
    simp only [Dispatch.derefResult,masked,Bool.false_eq_true,ite_false,ite_true] at answer
  · exact ⟨answer,rfl⟩
  contradiction

theorem invalidated (run : Runs δ h p f out)
    (live : Slot h o slot) (missing : ¬Slot f o slot) :
    ∃ es before after, Recording.Runs @emit δ h p f out es ∧
      Event.replace o (some before) after ∈ es ∧
      before.weakRefTarget = some slot ∧ after.weakRefTarget ≠ some slot ∧
      ¬Edit before after := by
  obtain ⟨es,logged⟩ := Recording.record @emit run
  obtain ⟨before,after,why⟩ := loss logged live missing
  exact ⟨es,before,after,logged,why⟩


section Interval
variable {env : JobSchedule.Environment} {t : JobSchedule.Trace} {Q : Type u}
    {hooks : HostHooks env t Q} {a n i : Nat}
    {r initial : Realm} {fn : ObjectId} {args : List Value}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- A projection for one agent between two cuts. Host work outside
the interval, including any earlier or later cleanup jobs, imposes
no obligations. At every ordinary tick there is a recording of the
actual program and its outcome with a check on each relevant leaf. -/
def During (hooks : HostHooks env t Q) (a n i : Nat) : Prop :=
  ∀ z, n ≤ z → z < i → Cut hooks z → ¬Starts hooks z →
    ∃ (β : Type) (body : Program β) (result : Outcome β) (log : List Event),
      Recording.Runs @emit (env.dispatch a) (t.heap z a) body (t.heap (z+1) a) result log ∧
      Authorized log

theorem During.steps {n i : Nat} (e : During hooks a n i) (le : n ≤ i)
    (start : Cut hooks n) (stop : Cut hooks i) : Steps hooks a n i := by
  by_cases eq : n = i
  · subst i; exact .refl
  by_cases starts : Starts hooks n
  · obtain ⟨j,p,b,registered⟩ := starts
    have before := b.interval
    have bound : j ≤ i := (stop n j p b registered).resolve_left (by omega)
    have rest : During hooks a j i := fun z lo => e z (by omega)
    exact (Steps.collect .refl registered).trans
      (rest.steps bound (after_batch registered) stop)
  · obtain ⟨_,_,_,_,logged,auth⟩ := e n (Nat.le_refl _) (by omega) start starts
    have next : Steps hooks a n (n+1) := .work .refl (.nested logged auth)
    have rest : During hooks a (n+1) i := fun z lo => e z (by omega)
    exact next.trans (rest.steps (by omega) (after_work start starts) stop)
termination_by i-n
decreasing_by all_goals omega

/-- The receiver and saved method can both be mutated by nested code.
A second call still has the same referent and exact kept-list update.
No globally cleanup-free schedule is required. -/
theorem During.consistent (e : During hooks a n i)
    (dispatch : env.dispatch a = ecmaDispatch initial opts host policy)
    (entry : Method r h fn)
    (first : Runs (env.dispatch a) h (call (.object fn) (.object o) args)
      (t.heap n a) (.ok v))
    (defined : v ≠ .undefined)
    (le : n ≤ i) (start : Cut hooks n) (stop : Cut hooks i)
    (sync : ∀ z, n ≤ z → z < i → hooks.synchronous z a)
    (again : List Value) (f : Heap) (out : Outcome Value) :
    Runs (env.dispatch a) (t.heap i a) (call (.object fn) (.object o) again) f out ↔
      f = WeakConstructors.keep (t.heap i a) v ∧ out = .ok v := by
  rw [dispatch] at first ⊢
  exact read_again entry first defined (e.steps le start stop) sync again f out

end Interval
end Ecma262.Runtime.WeakContinuity.Extended
