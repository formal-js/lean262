module

public import Ecma262.Runtime.JobSchedule
public import Ecma262.Runtime.Context
public import Ecma262.Runtime.ClosureIterators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakModel

open WeakProcessing

/-- The abstract identity, as distinct from an ObjectId or SymbolId in
one agent's heap. Local names in two heaps need not refer to the same
identity. They may also be different names for a single identity. -/
structure Names where
  name : Nat → Value → Value
  localName : Nat → Value → Option Value
  kind : ∀ a v, (name a v).kind = v.kind
  inverse : ∀ a global v, localName a global = some v ↔ name a v = global

def Names.shared : Names where
  name := fun _ v => v
  localName := fun _ => some
  kind := by intros; rfl
  inverse := by simp [eq_comm]

def Names.targets (names : Names) (a : Nat) (xs : Targets) : Targets :=
  xs.filterMap (names.localName a)

theorem Names.mem_targets (names : Names) {a : Nat} {v : Value} {xs : Targets} :
    v ∈ names.targets a xs ↔ names.name a v ∈ xs := by
  simp [targets,names.inverse]

theorem Names.local_identities (names : Names) {xs} (ids : identities xs) (a : Nat) :
    identities (names.targets a xs) := by
  intro v hv
  simpa only [names.kind] using ids _ (names.mem_targets.mp hv)

theorem Names.shared_targets (a : Nat) (xs : Targets) : shared.targets a xs = xs := by
  simp [shared,targets]

/-- Interpret the hypothetical operation *at* WeakRefDeref, after
RequireInternalSlot. In particular an invalid receiver still throws,
and dereferencing an unmasked non-empty target still appends it. -/
def hypotheticalDeref (localSet : Targets) (slot : Option Value) : Program Value :=
  match slot with
  | some v => if v ∈ localSet then return .undefined else weakRefDeref slot
  | none => weakRefDeref none

def prototypeDeref (localSet : Targets) (recv : Value) : Program Value := do
  let obj ← requireObject recv
  let some slot := (← read obj).weakRefTarget | .raise .typeError
  hypotheticalDeref localSet slot

/-- Only the WeakRefDeref command is interpreted differently.
All dispatch tables (including user-provided host methods), callbacks,
nested programs and job code remain intact. -/
def obliviousDispatch (δ : Dispatch) (localSet : Targets) : Dispatch :=
  {δ with maskedTarget := fun v => decide (v ∈ localSet)}

/-- An explicit mask in an abstract query can be evaluated by any
dispatcher that does not suppress additional identities. -/
def Compatible (δ : Dispatch) (xs : Targets) : Prop :=
  ∀ v, δ.maskedTarget v = true → v ∈ xs

theorem oblivious_compatible (δ : Dispatch) (xs : Targets) :
    Compatible (obliviousDispatch δ xs) xs :=
  fun _ yes => of_decide_eq_true yes

theorem empty_dispatch (δ : Dispatch) (normal : Compatible δ []) :
    obliviousDispatch δ [] = δ := by
  have eq : (fun v : Value => decide (v ∈ ([] : Targets))) = δ.maskedTarget := by
    funext v
    have no : δ.maskedTarget v ≠ true := fun yes => List.not_mem_nil (normal v yes)
    simp [Bool.eq_false_iff.mpr no]
  unfold obliviousDispatch
  rw [eq]

private def DResult (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.derefTarget v,out => f = δ.derefHeap h v ∧ out = .ok (δ.derefResult v)
  | _,_,_ => True

private theorem read_target {δ : Dispatch} {h f : Heap} {cmd : Command α} {out}
    (step : Executes δ h cmd f out) : DResult δ h f cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

theorem target_iff {δ : Dispatch} {h f : Heap} {v : Value} {out} :
    Runs δ h (weakRefDeref (some v)) f out ↔
      f = δ.derefHeap h v ∧ out = .ok (δ.derefResult v) := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl⟩ := read_target cmd
      cases rest
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step .derefTarget .done

theorem hidden_target {δ : Dispatch} {h f : Heap} {v : Value} {out}
    {xs : Targets} (member : v ∈ xs) :
    Runs (obliviousDispatch δ xs) h (weakRefDeref (some v)) f out ↔
      f = h ∧ out = .ok .undefined := by
  rw [target_iff]
  simp [Dispatch.derefHeap,Dispatch.derefResult,obliviousDispatch,member]

theorem masked {v : Value} {xs : Targets} (mem : v ∈ xs) :
    hypotheticalDeref xs (some v) = .done .undefined := by
  simp [hypotheticalDeref,mem]
  rfl

theorem unaffected {v : Value} {xs : Targets} (outside : v ∉ xs) :
    hypotheticalDeref xs (some v) = weakRefDeref (some v) := by
  simp [hypotheticalDeref,outside]

/-- Actions of a residual computation, with explicit identity observations.
Pure equality is normally erased by Program.bind, so it must be recorded
at its source. Merely computing a comparison need not expose its result.
The last constructor covers other observation sites, including host code. -/
inductive Action where
  | deref (recv : Value)
  | strict (lhs rhs : Value)
  | mapGet (r : Realm) (receiver key : Value)
  | other (action : Program Value) (identitiesUsed : Value → Prop)

def Action.program (xs : Targets) : Action → Program Value
  | .deref recv => prototypeDeref xs recv
  | .strict x y => return .boolean (x.isStrictlyEqual y)
  | .mapGet r recv k => ClosureIterators.mapMethod r .get recv [k]
  | .other p _ => p

def Action.uses (act : Action) (result : Outcome Value) (v : Value) : Prop :=
  match act with
  | .deref _ => False
  | .strict x y => v = x ∨ v = y
  | .mapGet _ _ k => v = k ∧ ∃ value, result = .ok value
  | .other _ usesIdentity => usesIdentity v

/-- Control includes the continuation, so a different result of deref can
change which later operations are reached. A tick may perform one action
or no action; a completed finite run has an idle tail. -/
structure Transition (Q : Type u) where
  agent : Nat
  action : Action
  resume : Outcome Value → Q
  result : Outcome Value

structure FutureTrace (Q : Type u) where
  control : Nat → Q
  heaps : Nat → World
  action : Nat → Option (Transition Q)

/-- Source control and observability belong to the surrounding program.
An implementation of this interface supplies the remaining instructions,
which identity uses are observable, and constraints on complete traces
(e.g. external inputs, jobs, memory and fairness). The draft gives examples
of identity observation, not an exhaustive list of such language sites. -/
structure Continuation (Q : Type u) where
  names : Names
  dispatch : Nat → Dispatch
  current : Q
  next : Q → Nat → Action → (Outcome Value → Q) → Prop
  /-- Steps of the environment, including collections and job boundaries.
  These cannot themselves witness an observation by the program. -/
  environment : Q → World → Q → World → Prop
  observable : FutureTrace Q → Nat → Value → Prop
  admits : FutureTrace Q → Prop

variable {Q : Type u}

/-- No observation can be justified by admitting an arbitrary string of
answers. Every step must follow control flow and have an actual runtime
derivation under the hypothetical dispatcher. -/
def Advances (p : Continuation Q) (xs : Targets) (t : FutureTrace Q) (n : Nat) : Prop :=
  match t.action n with
  | none => (t.control (n+1) = t.control n ∧ t.heaps (n+1) = t.heaps n) ∨
      p.environment (t.control n) (t.heaps n) (t.control (n+1)) (t.heaps (n+1))
  | some op =>
    p.next (t.control n) op.agent op.action op.resume ∧
    t.control (n+1) = op.resume op.result ∧
    (∀ b, b ≠ op.agent → t.heaps (n+1) b = t.heaps n b) ∧
    let localSet := p.names.targets op.agent xs
    Runs (obliviousDispatch (p.dispatch op.agent) localSet) (t.heaps n op.agent)
      (op.action.program localSet) (t.heaps (n+1) op.agent) op.result

structure Hypothetical (p : Continuation Q) (w : World) (xs : Targets)
    (t : FutureTrace Q) : Prop where
  start : t.control 0 = p.current
  same : t.heaps 0 = w
  steps : ∀ n, Advances p xs t n
  admissible : p.admits t

def observes (p : Continuation Q) (t : FutureTrace Q) (global : Value) :=
  ∃ n op v, t.action n = some op ∧ op.action.uses op.result v ∧
    p.observable t n v ∧ p.names.name op.agent v = global

def Live (p : Continuation Q) (w : World) (xs : Targets) : Prop :=
  (∃ a v, p.names.name a v ∈ xs ∧ v ∈ (w a).keptAlive) ∨
    ∃ t, Hypothetical p w xs t ∧ ∃ v ∈ xs, observes p t v

/-- The individual form quantifies over sets, including non-singletons. -/
def IndividuallyLive (p : Continuation Q) (w : World) (v : Value) :=
  ∀ xs, identities xs → v ∈ xs → Live p w xs

private def ReadResult (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .read obj, r => ∃ c, h.objects obj = some c ∧ h' = h ∧ r = .ok c
  | _, _, _ => True

private theorem read_result {δ : Dispatch} {h h' : Heap} {cmd : Command α}
    {r} (exec : Executes δ h cmd h' r) : ReadResult h h' cmd r := by
  cases exec <;> try exact True.intro
  case read c => exact ⟨_,c,rfl,rfl⟩

private theorem done_result {δ : Dispatch} {h h' : Heap} {v : Value} {r}
    (run : Runs δ h (.done v) h' r) : h' = h ∧ r = .ok v := by
  cases run
  exact ⟨rfl,rfl⟩

theorem Hypothetical.masked_result {p : Continuation Q} {w xs t}
    (future : Hypothetical p w xs t) {n op o c v}
    (atIndex : t.action n = some op) (deref : op.action = .deref (.object o))
    (found : (t.heaps n op.agent).objects o = some c)
    (target : c.weakRefTarget = some (some v)) (member : p.names.name op.agent v ∈ xs) :
    op.result = .ok .undefined ∧ t.heaps (n+1) op.agent = t.heaps n op.agent ∧
    t.control (n+1) = op.resume (.ok .undefined) := by
  have advance := future.steps n
  unfold Advances at advance
  rw [atIndex] at advance
  obtain ⟨_,next,_,run⟩ := advance
  rw [deref] at run
  simp only [Action.program,prototypeDeref, requireObject, read, Program.issue,
    Bind.bind,Program.bind,Program.done] at run
  cases run with
  | step cmd tail =>
    obtain ⟨d,lookup,rfl,rfl⟩ := read_result cmd
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    simp only [Program.bind,target,masked (p.names.mem_targets.mpr member)] at tail
    obtain ⟨same,answer⟩ := done_result tail
    exact ⟨answer,same,next.trans (congrArg op.resume answer)⟩

/-- A valid extension at position cut in the surrounding multi-agent
execution. The heap at the cut includes references kept by earlier work.
A future does not start a new agent with a fresh kept-alive list. -/
structure InWorld {A C V : Type} {world : Memory.World A C V}
    (schedule : Memory.Scheduling world) (cut : Nat) (t : FutureTrace Q) : Prop where
  progress : Memory.ForwardProgress schedule
  embedding : Memory.Embedding schedule
  memory : ∀ c, ∃ witness : Memory.ExecutionWitness (world.graph c),
    witness.history = world.history c
  heap : ∀ n a, t.heaps n (world.groups.signifier a) = (world.state (cut+n) a).heap
  agents : ∀ n op, t.action n = some op →
    ∃ a, world.groups.signifier a = op.agent ∧ schedule.evaluates (cut+n) a
  kept : ∀ n i v, v ∈ (t.heaps n i).keptAlive → ∃ a, world.groups.signifier a = i

theorem InWorld.kept_iff {A C V : Type} {world : Memory.World A C V}
    {schedule : Memory.Scheduling world} {cut} {t : FutureTrace Q}
    (inWorld : InWorld schedule cut t) (names : Names) (xs : Targets) (n : Nat) :
    (∃ i v, names.name i v ∈ xs ∧ v ∈ (t.heaps n i).keptAlive) ↔
    ∃ a v, names.name (world.groups.signifier a) v ∈ xs ∧
      v ∈ (world.state (cut+n) a).heap.keptAlive := by
  constructor
  · rintro ⟨i,v,member,kept⟩
    obtain ⟨a,rfl⟩ := inWorld.kept n i v kept
    exact ⟨a,v,member,by rwa [← inWorld.heap]⟩
  · rintro ⟨a,v,member,kept⟩
    exact ⟨_,v,member,by rwa [inWorld.heap]⟩

/-- The set of targets may be a proper subset of the non-live values.
Issuance is optional for *each* cleared registration. Clearing is one
simultaneous transformation of the whole world. -/
structure Sweep (p : Continuation Q) (w : World) where
  targets : Targets
  distinct : targets.Nodup
  allowed : identities targets
  dead : ¬Live p w targets
  requests : Nat → Requests
  registrations : ∀ a, eligible (w a) (p.names.targets a targets) (requests a)

variable {p : Continuation Q} {w : World}

def Sweep.clear (s : Sweep p w) (posted : Nat → Requests) : World :=
  fun a => clearHeap (w a) (p.names.targets a s.targets) (posted a)

theorem Sweep.no_kept_alias (s : Sweep p w) {a b : Nat} {v u : Value}
    (kept : v ∈ (w a).keptAlive) (same : p.names.name a v = p.names.name b u) :
    u ∉ p.names.targets b s.targets :=
  fun mem => s.dead (.inl ⟨a,v,same.symm ▸ (p.names.mem_targets.mp mem),kept⟩)

theorem Sweep.alias_survives (s : Sweep p w) (posted : Nat → Requests)
    {a b : Nat} {v u : Value} {o c} (kept : v ∈ (w a).keptAlive)
    (same : p.names.name a v = p.names.name b u) (found : (w b).objects o = some c)
    (ref : c.weakRefTarget = some (some u)) :
    ∃ d, (s.clear posted b).objects o = some d ∧ d.weakRefTarget = some (some u) := by
  have outside := s.no_kept_alias kept same
  refine ⟨clearCell (p.names.targets b s.targets) c,by simp [Sweep.clear,clearHeap,found],?_⟩
  simp [clearCell,ref,clearTarget,Option.filter,outside]

theorem Sweep.all_aliases_cleared (s : Sweep p w) (posted : Nat → Requests)
    {a : Nat} {v : Value} (member : p.names.name a v ∈ s.targets)
    {o c} (found : (w a).objects o = some c) :
    ∃ d, (s.clear posted a).objects o = some d ∧
      (c.weakRefTarget = some (some v) → d.weakRefTarget = some none) ∧
      (∀ entries, d.weakMapData = some entries → Collections.lookup v entries = none) ∧
      (∀ entries, d.weakSetData = some entries → Collections.lookup v entries = none) ∧
      (∀ slots (i : Nat) (cell : FinalizationCell), c.finalization = some slots → slots.cells[i]? = some cell →
        cell.target = some v → ∃ after, d.finalization = some after ∧
          after.cells[i]? = some {cell with target := none}) := by
  have localMember := p.names.mem_targets.mpr member
  have ids := p.names.local_identities s.allowed a
  refine ⟨clearCell (p.names.targets a s.targets) c,by simp [clear,clearHeap,found],?_,?_,?_,?_⟩
  · intro ref
    simp [clearCell,ref,clearTarget,Option.filter,localMember]
  · intro entries data
    obtain ⟨st,stored,rfl⟩ := Option.map_eq_some_iff.mp data
    change c.weakMapData.map (fun es => CollectionCost.Storage.load
      (clearEntries (p.names.targets a s.targets) es)) = some st at stored
    obtain ⟨es,_,rfl⟩ := Option.map_eq_some_iff.mp stored
    exact no_weak_key ids localMember es
  · intro entries data
    obtain ⟨st,stored,rfl⟩ := Option.map_eq_some_iff.mp data
    change c.weakSetData.map (fun es => CollectionCost.Storage.load
      (clearEntries (p.names.targets a s.targets) es)) = some st at stored
    obtain ⟨es,_,rfl⟩ := Option.map_eq_some_iff.mp stored
    exact no_weak_key ids localMember es
  · intro slots i cell reg selected target
    refine ⟨clearRegistry (p.names.targets a s.targets) slots,by simp [clearCell,reg],?_⟩
    simp [clearRegistry,selected,target,clearTarget,Option.filter,localMember]

/-- Project marked dereference sites of the residual program, with
their actual target and returned result. Calls nested inside unmarked
program fragments are governed by obliviousDispatch as well. -/
def FutureTrace.deref (t : FutureTrace Q) (n : Nat) : Option (Value × Value) :=
  match t.action n with
  | some op =>
    match op.action with
    | .deref (.object o) =>
      match (t.heaps n op.agent).objects o with
      | some c =>
        match c.weakRefTarget with
        | some (some target) =>
          match op.result with
          | .ok v => some (target,v)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def FutureTrace.project (t : FutureTrace Q) (p : Continuation Q) : Future :=
  ⟨t.deref,fun i x => ∃ op u, t.action i = some op ∧ op.action.uses op.result u ∧
    p.observable t i u ∧ p.names.name op.agent u = x⟩

theorem Hypothetical.oblivious {t : FutureTrace Q} {xs} (h : Hypothetical p w xs t)
    (shared : p.names = Names.shared) : (t.project p).oblivious xs := by
  intro i v result recorded member
  change t.deref i = some (v,result) at recorded
  unfold FutureTrace.deref at recorded
  split at recorded <;> try contradiction
  rename_i op action
  split at recorded <;> try contradiction
  rename_i o deref
  split at recorded <;> try contradiction
  rename_i cell found
  split at recorded <;> try contradiction
  rename_i target slotSome
  split at recorded <;> try contradiction
  rename_i answer ret
  cases recorded
  have masked := h.masked_result action deref found slotSome
    (by rw [shared]; exact member)
  rw [ret] at masked
  exact Except.ok.inj masked.1

/-- Specializing to a common naming convention recovers the original
weak-processing step and its single-world Future interface. -/
def asValidFuture (p : Continuation Q) : ValidFuture := fun w xs f =>
  ∃ t, Hypothetical p w xs t ∧ f = t.project p

theorem live_shared (shared : p.names = Names.shared) (w : World) (xs : Targets) :
    Live p w xs ↔ WeakProcessing.live (asValidFuture p) w xs := by
  constructor
  · rintro (⟨a,v,member,kept⟩|⟨t,h,v,mem,n,op,u,step,uses,obs,eq⟩)
    · rw [shared] at member
      exact .inl ⟨a,v,member,kept⟩
    · exact .inr ⟨t.project p,⟨t,h,rfl⟩,h.oblivious shared,n,v,mem,op,u,step,uses,obs,eq⟩
  · rintro (⟨a,v,member,kept⟩|⟨f,⟨t,h,rfl⟩,_,n,v,mem,seen⟩)
    · exact .inl ⟨a,v,by rw [shared]; exact member,kept⟩
    · exact .inr ⟨t,h,v,mem,n,seen⟩

theorem Sweep.shared_step (s : Sweep p w) (same : p.names = Names.shared)
    (posted : Nat → Requests) (subset : ∀ a, posted a ⊆ s.requests a)
    (unique : ∀ a, (posted a).Nodup) :
    Collect (asValidFuture p) w (s.clear posted) := by
  have eq : s.clear posted = fun a => clearHeap (w a) s.targets (posted a) := by
    funext a
    simp [clear,same,Names.shared_targets]
  rw [eq]
  refine .clear s.targets posted s.allowed (fun h => s.dead ((live_shared same w _).mpr h)) ?_
  intro a
  have ok := s.registrations a
  rw [same,Names.shared_targets] at ok
  exact ⟨unique a,fun o i hi => ok.2 o i (subset a hi)⟩

def hostEnqueueFinalizationRegistryCleanupJob (issuer : Nat) (registry : ObjectId) :
    JobSchedule.Enqueue := ⟨issuer,.cleanup registry⟩

abbrev Registration := ObjectId × Nat

def targetOf (h : Heap) (r : Registration) : Option Value := do
  let slots ← (← h.objects r.1).finalization
  (← slots.cells[r.2]?).target

/-- A single atomic collection can request many jobs. The host trace has
one ticket per position. Positions in [first, after) are the serialization
of these hook calls; no code observes a partially collected heap. The
implementation's optional choice (requests) is separate from the host's
ability to schedule a requested job (possible). -/
structure Batch (t : JobSchedule.Trace) (first after : Nat) (p : Continuation Q) where
  sweep : Sweep p (t.heap first)
  possible : Nat → Registration → Prop
  posted : Nat → Requests
  subset : ∀ a, (posted a).Sublist (sweep.requests a)
  exactPosts : ∀ a r, r ∈ posted a ↔ r ∈ sweep.requests a ∧ possible a r
  ticket : Nat → Registration → Nat
  fresh : ∀ a b r s, r ∈ posted a → s ∈ posted b → ticket a r = ticket b s → a = b ∧ r = s
  ordered : ∀ a (i j : Nat) r s, (posted a)[i]? = some r → (posted a)[j]? = some s →
    i < j → ticket a r < ticket a s
  /-- The outer traversal is over targets, then registries. Its order
  is a choice of enumeration of the set, not the later job order. -/
  targetOrder : ∀ a b r s (i j : Nat) u v, r ∈ posted a → s ∈ posted b →
    targetOf (t.heap first a) r = some u → targetOf (t.heap first b) s = some v →
    sweep.targets[i]? = some (p.names.name a u) → sweep.targets[j]? = some (p.names.name b v) →
    i < j → ticket a r < ticket b s
  interval : first < after
  issue : ∀ a r, r ∈ posted a → first ≤ ticket a r ∧ ticket a r < after ∧
    t.issued (ticket a r) = some (hostEnqueueFinalizationRegistryCleanupJob a r.1)
  only : ∀ i e, first ≤ i → i < after → t.issued i = some e →
    ∃ a r, r ∈ posted a ∧ ticket a r = i
  atomic : ∀ i, first ≤ i → i < after → t.begins i = none ∧ ∀ a, ¬t.evaluatingCode i a
  finish : t.heap after = sweep.clear posted

/-- A synchronous sequence can extend beyond the end of a single job.
The host marks any additional intervals it treats as synchronous. -/
structure HostHooks (env : JobSchedule.Environment) (t : JobSchedule.Trace)
    (Q : Type u) where
  jobs : JobSchedule.RunJobs env t
  synchronous : Nat → Nat → Prop
  executing : ∀ n a, t.evaluatingCode n a → synchronous n a
  inJob : ∀ n a, t.inside n a → synchronous n a
  clear : Nat → Nat → Prop
  reset : ∀ n a, clear n a → ¬synchronous n a ∧ (t.heap n a).contexts = [] ∧
    Runs (env.dispatch a) (t.heap n a) clearKeptObjects (t.heap (n+1) a) (.ok ())
  between : ∀ n d a o, t.started n d (hostEnqueueFinalizationRegistryCleanupJob a o) →
    ¬synchronous n a
  retained : ∀ n a, ¬clear n a → ∃ added,
    (t.heap (n+1) a).keptAlive = (t.heap n a).keptAlive ++ added
  names : Names
  controlAt : Nat → Continuation Q
  batch : ∀ first after (p : Continuation Q), Batch t first after p → Prop
  sameProgram : ∀ n m p b, batch n m p b →
    p = controlAt n ∧ p.names = names ∧ p.dispatch = env.dispatch
  disjoint : ∀ n m i j p q b c, batch n m p b → batch i j q c →
    m ≤ i ∨ j ≤ n ∨ (n = i ∧ m = j ∧ p = q ∧ HEq b c)
  provenance : ∀ i a o, t.issued i = some (hostEnqueueFinalizationRegistryCleanupJob a o) →
    ∃ n m p b, batch n m p b ∧ n ≤ i ∧ i < m

namespace HostHooks
variable {env : JobSchedule.Environment} {t : JobSchedule.Trace}
    (host : HostHooks env t Q)
include host

theorem clear_between {n a} (clear : host.clear n a) :
    ¬t.inside n a ∧ ¬t.evaluatingCode n a ∧
    Boundary (env.dispatch a) (t.heap n a) (t.heap (n+1) a) := by
  obtain ⟨between,idle,step⟩ := host.reset n a clear
  exact ⟨fun h => between (host.inJob n a h),fun h => between (host.executing n a h),
    .clear idle step⟩

theorem origin {i a o} (post : t.issued i = some (hostEnqueueFinalizationRegistryCleanupJob a o)) :
    ∃ n m p b, host.batch n m p b ∧ ∃ j c slots cell v,
      (o,j) ∈ b.sweep.requests a ∧ b.possible a (o,j) ∧ b.ticket a (o,j) = i ∧
      (t.heap n a).objects o = some c ∧ c.finalization = some slots ∧
      slots.cells[j]? = some cell ∧ cell.target = some v ∧
      p.names.name a v ∈ b.sweep.targets := by
  obtain ⟨n,m,p,b,batch,lo,hi⟩ := host.provenance i a o post
  obtain ⟨k,⟨obj,j⟩,inPost,ticket⟩ := b.only i _ lo hi post
  have issue := (b.issue k (obj,j) inPost).2.2
  rw [ticket,post] at issue
  cases issue
  obtain ⟨chosen,possible⟩ := (b.exactPosts a _).mp inPost
  obtain ⟨c,slots,cell,v,found,reg,atIndex,target,member⟩ :=
    (b.sweep.registrations a).2 obj j chosen
  exact ⟨n,m,p,b,batch,j,c,slots,cell,v,chosen,possible,ticket,found,reg,atIndex,target,
    p.names.mem_targets.mp member⟩

theorem eventual_cleanup {first after p} {b : Batch t first after p}
    (_recorded : host.batch first after p b) {a r} (chosen : r ∈ b.sweep.requests a)
    (canSchedule : b.possible a r) :
    ∃ n d, t.started n d (hostEnqueueFinalizationRegistryCleanupJob a r.1) ∧
      d.ticket = b.ticket a r ∧ after ≤ n ∧ ¬host.synchronous n a ∧
      (t.heap n a).contexts = [] ∧ (t.heap d.finish a).contexts = [] ∧
      Runs (env.dispatch a) (t.heap d.invoke a) (finalizationJob r.1)
        (t.heap d.returned a) (.ok ()) := by
  have posted := (b.exactPosts a r).mpr ⟨chosen,canSchedule⟩
  obtain ⟨lo,_,issue⟩ := b.issue a r posted
  obtain ⟨n,d,start,ticket,lt,_⟩ := host.jobs.admittedLater issue
  have later : after ≤ n := by
    apply Nat.le_of_not_lt
    intro hn
    have impossible := (b.atomic n (by omega) hn).1.symm.trans start.1
    contradiction
  obtain ⟨e,issued,deliver⟩ := host.jobs.executes n d start.1
  obtain rfl := Option.some.inj (issued.symm.trans start.2)
  have run := deliver.2.2.2.2.2.2
  cases run with
  | run _ idle _ _ _ invoke _ empty =>
    cases invoke with
    | cleanup call =>
      exact ⟨n,d,start,ticket,later,host.between _ _ _ _ start,idle,empty,call⟩

theorem not_during_code {n d a o}
    (start : t.started n d (hostEnqueueFinalizationRegistryCleanupJob a o)) :
    ¬t.evaluatingCode n a ∧ ¬t.inside n a :=
  ⟨fun h => host.between _ _ _ _ start (host.executing _ _ h),
    fun h => host.between _ _ _ _ start (host.inJob _ _ h)⟩

theorem kept_through_sequence {a n m v} (le : n ≤ m)
    (held : v ∈ (t.heap n a).keptAlive)
    (sync : ∀ k, n ≤ k → k < m → host.synchronous k a) :
    v ∈ (t.heap m a).keptAlive := by
  induction le with
  | refl => exact held
  | @step k le ih =>
    have no : ¬host.clear k a := fun clear =>
      (host.reset k a clear).1 (sync k le (Nat.lt_succ_self _))
    obtain ⟨_,append⟩ := host.retained k a no
    rw [append]
    exact List.mem_append_left _ (ih (fun i lo hi => sync i lo (by omega)))

theorem protected_across_agents {first after p} {b : Batch t first after p}
    (registered : host.batch first after p b) {n a k v u o c} (before : n ≤ first)
    (sync : ∀ i, n ≤ i → i < first → host.synchronous i a)
    (held : v ∈ (t.heap n a).keptAlive)
    (same : host.names.name a v = host.names.name k u)
    (found : (t.heap first k).objects o = some c)
    (ref : c.weakRefTarget = some (some u)) :
    ∃ d, (t.heap after k).objects o = some d ∧ d.weakRefTarget = some (some u) := by
  have kept := host.kept_through_sequence before held sync
  rw [b.finish]
  have names := (host.sameProgram _ _ _ _ registered).2.1
  exact b.sweep.alias_survives b.posted kept (by rw [names]; exact same) found ref

end HostHooks
end Ecma262.Runtime.WeakModel
