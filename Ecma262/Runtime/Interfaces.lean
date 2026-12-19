module

public import Ecma262.Runtime.Async
public import Ecma262.Runtime.Generator
public import Ecma262.Runtime.IteratorEager
public import Ecma262.Runtime.Laws

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Interfaces

/-- The two columns of an interface table are observations of the same
object, including inherited properties. HasProperty and Get are probes
from the same snapshot. They are *not* extra steps inserted in a consumer
algorithm, which might otherwise run user code twice. -/
def PropertyAt (δ : Dispatch) (h : Heap) (o : ObjectId) (k : Key) (v : Option Value) : Prop :=
  (∃ h', Runs δ h (hasProperty o k) h' (.ok v.isSome)) ∧
  ∀ x, v = some x → ∃ h', Runs δ h (get o k) h' (.ok x)

def Provides (δ : Dispatch) (r : Realm) (h : Heap) (o : ObjectId) (k : Key) : Prop :=
  (∃ h', Runs δ h (hasProperty o k) h' (.ok true)) ∧
  ∃ fn h', Runs δ h (getMethod r (.object o) k) h' (.ok (some fn))

/-- The iterator's *intended* step, independently of the representation
it returns. An undefined element is still an element. -/
inductive Step where
  | element (value : Value)
  | finished (result : Option Value)

def Step.done : Step → Bool
  | .element _ => false
  | .finished _ => true

def Step.value : Step → Option Value
  | .element x => some x
  | .finished x => x

/-- The absence of a return value permits both a missing property and
an explicit undefined. Only a missing done defaults to false. -/
def IteratorResult (δ : Dispatch) (h : Heap) (answer : Value) (s : Step) : Prop :=
  ∃ o, answer = .object o ∧
    (PropertyAt δ h o (key "done") (some (.boolean s.done)) ∨
      (s.done = false ∧ PropertyAt δ h o (key "done") none)) ∧
    (PropertyAt δ h o (key "value") (some (s.value.getD .undefined)) ∨
      (s.value = none ∧ PropertyAt δ h o (key "value") none))

inductive Mode where
  | sync | async
  deriving DecidableEq

def Mode.openKey (r : Realm) : Mode → Key
  | .sync => .sym r.iteratorSymbol
  | .async => .sym r.asyncIteratorSymbol

def Mode.disposeKey (r : Realm) : Mode → Key
  | .sync => .sym r.disposeSymbol
  | .async => .sym r.asyncDisposeSymbol

/-- A projection of a runtime execution onto interface observations.
Index calls by the instant they begin, not by the order in which their
promises settle. Method lookup can be much earlier (cached next and
captured disposers). The invocation interval includes the actual Call
derivation, with arbitrary arguments and possible exceptional completion. -/
structure Invocation (δ : Dispatch) (r : Realm) (heap : Nat → Heap) (start : Nat) where
  receiver : ObjectId
  property : Key
  method : ObjectId
  args : List Value
  lookup : Nat
  cached : Nat
  stop : Nat
  answer : Outcome Value
  order : lookup ≤ cached ∧ cached ≤ start ∧ start ≤ stop
  get : Runs δ (heap lookup) (Runtime.get receiver property) (heap cached) (.ok (.object method)) ∨
    Runs δ (heap lookup) (getMethod r (.object receiver) property) (heap cached) (.ok (some method))
  run : Runs δ (heap start) (call (.object method) (.object receiver) args) (heap stop) answer

/-- Contracts are checked on the projected calls and snapshots supplied
by a run. The projection includes each settlement within the observation
window. Between interactions the object can be mutated by unrelated code.
These contracts do not generate possible global heap histories. -/
structure Trace (δ : Dispatch) (r : Realm) where
  heap : Nat → Heap
  calls : (i : Nat) → Option (Invocation δ r heap i)

variable {δ : Dispatch} {r : Realm} (t : Trace δ r)

abbrev Event (i : Nat) := Invocation δ r t.heap i

def At {i : Nat} (o : ObjectId) (k : Key) (c : Event t i) : Prop :=
  t.calls i = some c ∧ c.receiver = o ∧ c.property = k

def PromiseStateAt (h : Heap) (v : Value) (state : PromiseState) : Prop :=
  ∃ o c slots, v = .object o ∧ h.objects o = some c ∧ c.promise = some slots ∧ slots.state = state

def Promise (h : Heap) (v : Value) := ∃ state, PromiseStateAt h v state

/-- A thenable need not have Promise internal slots. Conversely a
genuine Promise is still a promise if its then method was shadowed. -/
def Thenable (δ : Dispatch) (h : Heap) (v : Value) : Prop :=
  ∃ o method h' h'', v = .object o ∧ Runs δ h (get o (key "then")) h' (.ok method) ∧
    Runs δ h' (isCallable method) h'' (.ok true)

/-- First settlement visible from the observation point, which can be
the return of an already-settled promise. Later mutations of the result
object do not retroactively change the answer. -/
def Settles (fromTime : Nat) (v : Value) (whenSeen : Nat) (result : Except Value Value) : Prop :=
  fromTime ≤ whenSeen ∧
  (∀ j, fromTime ≤ j → j < whenSeen →
    ∃ fs rs, PromiseStateAt (t.heap j) v (.pending fs rs)) ∧
  PromiseStateAt (t.heap whenSeen) v (match result with
    | .ok x => .fulfilled x | .error e => .rejected e)

def IsReply {i : Nat} (mode : Mode) (c : Event t i) (j : Nat) (v : Value) : Prop :=
  match mode with
  | .sync => j = c.stop ∧ c.answer = .ok v
  | .async => ∃ p, c.answer = .ok p ∧ Settles t c.stop p j (.ok v)

/-- An exception does not supply a return value. In particular throw
may itself throw. A rejected or still pending promise has no fulfillment
value to check. An ordinary thenable is insufficient in the async case. -/
def RequiredReply {i : Nat} (mode : Mode) (c : Event t i) (s : Step) : Prop :=
  (mode = .async → ∀ p, c.answer = .ok p → Promise (t.heap c.stop) p) ∧
  ∀ j v, IsReply t mode c j v → IteratorResult δ (t.heap j) v s

def IterationMethod (k : Key) : Prop :=
  k = key "next" ∨ k = key "return" ∨ k = key "throw"

/-- Required next and conditional obligations for calls to the two
optional methods. The step specification is indexed by invocation, so
a return or throw may *yield* and different calls can return different
objects, values, or completion statuses. No claim of purity or stability
of a getter is needed. -/
def Iterator (mode : Mode) (o : ObjectId) (fromTime : Nat) (steps : Nat → Step) : Prop :=
  Provides δ r (t.heap fromTime) o (key "next") ∧
  ∀ i (c : Event t i), fromTime ≤ i → At t o c.property c →
    IterationMethod c.property → RequiredReply t mode c (steps i)

/-- Both iterator factories return the iterator directly. Even the
async iterable factory does not return a promise *for* an iterator. -/
def Iterable (mode : Mode) (o : ObjectId) (fromTime : Nat) : Prop :=
  Provides δ r (t.heap fromTime) o (mode.openKey r) ∧
  ∀ i (c : Event t i), fromTime ≤ i → At t o (mode.openKey r) c →
    ∀ v, c.answer = .ok v → ∃ iterator steps, v = .object iterator ∧
      Iterator t mode iterator c.stop steps

/-- A claim to implement an optional method adds a callable property
to the required next method. Its call contract is already conditional
in Iterator. Objects can implement neither, either, or both. -/
def WithOptionalMethod (mode : Mode) (o : ObjectId) (fromTime : Nat) (steps : Nat → Step)
    (k : Key) : Prop :=
  Iterator t mode o fromTime steps ∧ (k = key "return" ∨ k = key "throw") ∧
    Provides δ r (t.heap fromTime) o k

def SyncIterable := Iterable t .sync
def AsyncIterable := Iterable t .async
def SyncIterator := Iterator t .sync
def AsyncIterator := Iterator t .async

/- Recommendations and typical responses are separate from Iterator. -/

/-- Once a previous next has returned (including a promise that fulfills
later), subsequent next calls should also return completed results. -/
def StaysDone (mode : Mode) (o : ObjectId) (steps : Nat → Step) : Prop :=
  ∀ i (a : Event t i) k (b : Event t k), At t o (key "next") a → At t o (key "next") b →
    i < k → a.stop ≤ k → (∃ j v, IsReply t mode a j v) → (steps i).done = true →
    (∃ j v, IsReply t mode b j v) ∧ (steps k).done = true

def PlainAsyncValues (o : ObjectId) (steps : Nat → Step) : Prop :=
  ∀ i (c : Event t i), At t o c.property c → IterationMethod c.property →
    ∀ j v, IsReply t .async c j v →
      let x := (steps i).value.getD .undefined
      ¬Promise (t.heap j) x ∧ ¬Thenable δ (t.heap j) x

def RejectsWith {i : Nat} (c : Event t i) (e : Value) : Prop :=
  ∃ p j, c.answer = .ok p ∧ Settles t c.stop p j (.error e)

/-- Conditional on using the return argument as the result. In the
async case a supplied promise may already be settled at call time. -/
def TypicalReturn {i : Nat} (mode : Mode) (c : Event t i) (s : Step) : Prop :=
  let arg := c.args.head?.getD .undefined
  let passes := fun v => (∃ j x, IsReply t mode c j x) ∧ s.done = true ∧
    s.value.getD .undefined = v
  let unwrap := mode = .async ∧ Promise (t.heap i) arg
  (unwrap → (∀ j v, Settles t i arg j (.ok v) → passes v) ∧
    (∀ j e, Settles t i arg j (.error e) → RejectsWith t c e)) ∧
  (¬unwrap → passes arg)

def TypicalThrow {i : Nat} (mode : Mode) (c : Event t i) (s : Step) : Prop :=
  let err := c.args.head?.getD .undefined
  (match mode with
    | .sync => c.answer = .error (.thrown err)
    | .async => RejectsWith t c err) ∨
  ((∃ j x, IsReply t mode c j x) ∧ s.done = true)

/-- A synchronous disposer may return *any* language value. The async
one must return a promise when it returns normally. -/
def DisposableOf (mode : Mode) (o : ObjectId) (fromTime : Nat) : Prop :=
  Provides δ r (t.heap fromTime) o (mode.disposeKey r) ∧
  ∀ i (c : Event t i), fromTime ≤ i → At t o (mode.disposeKey r) c →
    mode = .async → ∀ p, c.answer = .ok p → Promise (t.heap c.stop) p

def Disposable := DisposableOf t .sync
def AsyncDisposable := DisposableOf t .async

/-- Completion of one asynchronous disposal, distinct from a stack's
internal flag, which is set *before* callbacks and awaits. -/
def DisposedBy {i : Nat} (c : Event t i) (now : Nat) : Prop :=
  ∃ p j v, c.answer = .ok p ∧ j ≤ now ∧ Settles t c.stop p j (.ok v)

/-- External resources (handles, streams, etc.) are identified by the
host. The log records attempts, including failed attempts. A retry on
an already released handle would repeat cleanup. -/
structure Cleanup where
  resource : Nat
  time : Nat
  released : Bool

structure ResourceLog where
  owned : List Nat
  work : Nat → List Cleanup

/-- Host effects are associated with invocations. Async work may
continue past method return, up to settlement of the returned promise. -/
def WorkDuring {i : Nat} (mode : Mode) (c : Event t i) (e : Cleanup) : Prop :=
  i ≤ e.time ∧
  match mode,c.answer with
  | .async,.ok p => ∀ j result, Settles t c.stop p j result → e.time ≤ j
  | _,_ => e.time ≤ c.stop

/-- Recommended explicit cleanup and repeat behavior. A failure on the
first call does not excuse an exception or rejection on a later call.
Order by invocation, including reentrant calls. -/
def RecommendedDisposal (mode : Mode) (o : ObjectId) (log : ResourceLog) : Prop :=
  let invokes := fun i (c : Event t i) => At t o (mode.disposeKey r) c
  (∀ i (a : Event t i), invokes i a → ∀ e ∈ log.work i, WorkDuring t mode a e) ∧
  (∀ i (a : Event t i), invokes i a → (∀ k (b : Event t k), invokes k b → i ≤ k) →
    ∀ resource ∈ log.owned, ∃ e ∈ log.work i, e.resource = resource) ∧
  (∀ i (a : Event t i) k (b : Event t k), invokes i a → invokes k b → i < k →
    (∃ v, b.answer = .ok v) ∧ (mode = .async → ∀ e, ¬RejectsWith t b e) ∧
    ∀ e ∈ log.work i, e.released = true →
      ∀ other ∈ log.work k, e.time < other.time → other.resource ≠ e.resource)


variable {t} {p : Value} {h : Heap} {u v : PromiseState}

theorem promise_state_unique (a : PromiseStateAt h p u) (b : PromiseStateAt h p v) : u = v := by
  obtain ⟨o,c,s,rfl,found,slot,rfl⟩ := a
  obtain ⟨o',c',s',obj,found',slot',rfl⟩ := b
  cases obj
  rw [found] at found'
  cases found'
  rw [slot] at slot'
  cases slot'
  rfl

theorem is_promise (δ : Dispatch) (proof : Promise h p) :
    Runs δ h (isPromise p) h (.ok true) := by
  obtain ⟨_,o,c,s,rfl,found,slot,_⟩ := proof
  refine .step (.read found) ?_
  change Runs δ h (.done c.hasPromiseState) h (.ok true)
  rw [Cell.hasPromiseState,slot]
  exact .done

theorem settlement_unique {i j k : Nat} {a b : Except Value Value}
    (first : Settles t i p j a) (second : Settles t i p k b) : j = k ∧ a = b := by
  obtain ⟨ij,prior,settled⟩ := first
  obtain ⟨ik,prior',settled'⟩ := second
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · obtain ⟨_,_,pending⟩ := prior' j ij lt
    cases a <;> cases promise_state_unique settled pending
  · subst k
    have eq := promise_state_unique settled settled'
    cases a <;> cases b <;> cases eq <;> exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,pending⟩ := prior k ik gt
    cases b <;> cases promise_state_unique settled' pending

theorem disposal_waits {i now j : Nat} {c : Event t i} {v : Value}
    (answer : c.answer = .ok p) (fulfilled : Settles t c.stop p j (.ok v)) :
    DisposedBy t c now ↔ j ≤ now := by
  constructor
  · rintro ⟨p',_,_,ans,le,settled⟩
    rw [answer] at ans
    cases ans
    rwa [(settlement_unique fulfilled settled).1]
  · exact fun le => ⟨p,j,v,answer,le,fulfilled⟩

theorem rejected_not_disposed {i : Nat} {c : Event t i} {e : Value}
    (rejected : RejectsWith t c e) (now : Nat) : ¬DisposedBy t c now := by
  obtain ⟨p,_,answer,bad⟩ := rejected
  rintro ⟨p',_,_,ans,_,good⟩
  rw [answer] at ans
  cases ans
  cases (settlement_unique good bad).2

theorem primitive_not_result {s : Step} (primitive : p.kind ≠ .object) :
    ¬IteratorResult δ h p s := by
  rintro ⟨_,rfl,_⟩
  exact primitive rfl

theorem next_must_return_object {o : ObjectId} {n i : Nat} {steps : Nat → Step}
    {c : Event t i} (conforms : SyncIterator t o n steps) (le : n ≤ i)
    (next : At t o (key "next") c) (answer : c.answer = .ok p) : p.kind = .object := by
  have reply := conforms.2 i c le ⟨next.1,next.2.1,rfl⟩ (.inl next.2.2)
  obtain ⟨_,rfl,_⟩ := reply.2 _ p ⟨rfl,answer⟩
  rfl

theorem async_next_must_fulfill_with_object {o : ObjectId} {n i j : Nat} {steps : Nat → Step}
    {c : Event t i} {x : Value} (conforms : AsyncIterator t o n steps) (le : n ≤ i)
    (next : At t o (key "next") c) (answer : c.answer = .ok p)
    (fulfilled : Settles t c.stop p j (.ok x)) : x.kind = .object := by
  have reply := conforms.2 i c le ⟨next.1,next.2.1,rfl⟩ (.inl next.2.2)
  obtain ⟨_,rfl,_⟩ := reply.2 j x ⟨p,answer,fulfilled⟩
  rfl

/-- The two successive ordinary data properties installed by
CreateIterResultObject, with no assumptions about Object.prototype. -/
def valueCell (r : Realm) (v : Value) : Cell :=
  let c := ordinaryWithSlots (some r.objectProto) []
  {c with base := c.base.put (key "value") ⟨.data v true,true,true⟩}

def resultCell (r : Realm) (v : Value) (done : Bool) : Cell :=
  let c := valueCell r v
  {c with base := c.base.put (key "done") ⟨.data (.boolean done) true,true,true⟩}

def resultHeap (h : Heap) (r : Realm) (o : ObjectId) (v : Value) (done : Bool) : Heap :=
  ((h.set o (ordinaryWithSlots (some r.objectProto) [])).set o (valueCell r v)).set o
    (resultCell r v done)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem create_result (r : Realm) {o : ObjectId} (fresh : h.objects o = none)
    (v : Value) (done : Bool) :
    Runs (objectDispatch r) h (createIterResultObject r v done)
      (resultHeap h r o v done) (.ok o) := by
  let c := ordinaryWithSlots (some r.objectProto) []
  have initial : (h.set o c).objects o = some c := h.get_set _ _
  have middle : ((h.set o c).set o (valueCell r v)).objects o = some (valueCell r v) :=
    Heap.get_set _ _ _
  refine .step (.alloc fresh) ?_
  refine .step (.invoke initial (body := saveChange o c (true,(valueCell r v).base))
    rfl (.step (.write initial) .done)) ?_
  exact .step (.invoke middle (body := saveChange o (valueCell r v) (true,(resultCell r v done).base))
    rfl (.step (.write middle) .done)) .done

theorem own_data (r : Realm) {o : ObjectId} {cell : Cell} {k : Key} {v : Value}
    {w e f : Bool} (live : h.objects o = some cell) (ordinary : cell.flavor = .ordinary)
    (data : cell.base.own k = some ⟨.data v w,e,f⟩) :
    PropertyAt (objectDispatch r) h o k (some v) := by
  constructor
  · refine ⟨h,.step (.invoke live (body := ordinaryHas o k) ?_ ?_) .done⟩
    · simp [objectDispatch,ordinary,ordinaryBody]
    · refine .step (.invoke live (body := .done (some ⟨.data v w,e,f⟩)) ?_ .done) .done
      simp [objectDispatch,ordinary,ordinaryBody,data]
  · rintro x eq
    cases eq
    exact ⟨h, ordinary_data_get r o k cell live ordinary data _⟩

theorem created_conforms (h : Heap) (r : Realm) (o : ObjectId) (s : Step) :
    IteratorResult (objectDispatch r) (resultHeap h r o (s.value.getD .undefined) s.done)
      (.object o) s := by
  let v := s.value.getD .undefined
  have live : (resultHeap h r o v s.done).objects o = some (resultCell r v s.done) :=
    Heap.get_set _ _ _
  refine ⟨o,rfl,.inl ?_,.inl ?_⟩
  · exact own_data (w := true) (e := true) (f := true) r live rfl rfl
  · exact own_data (w := true) (e := true) (f := true) r live rfl rfl

/-- A completed generator honors persistence on every next, with any
input value. The proof performs allocation and both ordinary definitions. -/
theorem completed_next (r : Realm) {g o : ObjectId} {cell : Cell} (input : Value)
    (live : h.objects g = some {cell with generatorSlots := some {asynchronous := false,state := .completed}})
    (fresh : h.objects o = none) :
    let h' := resultHeap h r o .undefined true
    Runs (objectDispatch r) h (generatorMethod r .next (.object g) input) h'
      (.ok (.object o)) ∧ IteratorResult (objectDispatch r) h' (.object o) (.finished none) ∧
      h'.objects g = h.objects g := by
  have ne : g ≠ o := by rintro rfl; rw [live] at fresh; cases fresh
  refine ⟨.step (.read live) ?_,
    created_conforms h r o (.finished none), ?_⟩
  · exact Runs.bind_normal (k := fun x => .done (Value.object x)) (create_result r fresh .undefined true) .done
  · simp only [resultHeap,Heap.get_other _ _ _ _ ne]

/-- Async-from-sync unwrap is given the unwrapped value by a fulfillment
reaction and constructs the same interface shape as a synchronous step. -/
theorem async_unwrap_result (r : Realm) {o : ObjectId} (fresh : h.objects o = none) (s : Step) :
    ∃ h', Runs (objectDispatch r) h (asyncUnwrap r s.done (s.value.getD .undefined)) h'
      (.ok (.object o)) ∧ IteratorResult (objectDispatch r) h' (.object o) s :=
  ⟨_,Runs.bind_normal (k := fun x => .done (Value.object x))
    (create_result r fresh (s.value.getD .undefined) s.done) .done,created_conforms h r o s⟩

/-- Cleanup required at the boundary of a block or module. This is a
program so that both termination and the suspension of await using have
their ordinary meaning. It reads the stack *after* evaluation. -/
def automaticDisposal (r : Realm) (env : EnvId) (kind : Mode) (pending : Completion) :
    Statement := do
  let resources ← resourcesOf env
  disposeResources r resources pending (if kind = .async then some (await r) else none)

variable {h₁ h₂ h₃ : Heap}

/-- For any completion of the body, including a throw, the block runs
the environment's disposers before restoring its caller's lexical scope. -/
theorem scope_disposes (r : Realm) (env : EnvId) (ctx : ExecutionContext) (rest : ContextStack)
    (kind : Mode) (body : Statement) {pending : Completion} {out : Outcome Completion}
    (evaluated : Runs δ {h with contexts := {ctx with lexical := some env} :: rest}
      (completed r body) h₁ (.ok pending))
    (disposed : Runs δ h₁ (automaticDisposal r env kind pending) h₂ out)
    (restored : Runs δ h₂ (finishLexicalScope ctx out) h₃ out) :
    Runs δ {h with contexts := ctx :: rest} (scopeWithDisposal r env body
      (if kind = .async then some (await r) else none)) h₃ out := by
  refine .step .contexts (.step .resolve (.step .contexts (.step .replaceTop ?_)))
  exact Runs.bind_normal (k := finishLexicalScope ctx)
    (Runs.bind_normal (k := automaticDisposal r env kind) evaluated disposed).capture restored

/-- Prefix of the actual Await ending exactly before suspension. -/
def prepareAwait (r : Realm) (v : Value) : Program Nat := do
  let promise ← promiseResolve r r.promiseConstructor v
  let index ← Program.issue .reserveSuspension
  let yes ← createPromiseClosure r (.resume index false) 1
  let no ← createPromiseClosure r (.resume index true) 1
  let _ ← performPromiseThen r promise (.object yes) (.object no)
  return index

theorem split_await (r : Realm) (v : Value) :
    await r v = Program.bind (prepareAwait r v) (fun i => .issue (.suspendAt i)) := by
  simp only [await,prepareAwait,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]
  rfl

theorem after_normal {p : Program α} {k : α → Program β}
    (first : Runs δ h p h₁ (.ok a))
    (rest : Suspends δ h₁ (k a) h₂ point resume) :
    Suspends δ h (Program.bind p k) h₂ point resume := by
  induction p generalizing h with
  | endWith outcome => cases first; exact rest
  | step op next ih =>
    cases first with
    | step cmd tail => exact .step cmd (ih _ tail rest)
  | saveGenerator g ctx task next _ ih =>
    cases first with
    | saveGenerator fresh tail => exact .saveGenerator fresh (ih _ tail rest)
  | startAsync ctx cap task next _ ih =>
    cases first with
    | startAsync start tail => exact .nested start (ih _ tail rest)
  | loop state body next _ ih =>
    cases first with
    | loop steps tail => exact .afterLoop steps (ih _ tail rest)

private theorem capture_bind (p : Program α) (k : α → Program β) :
    (Program.bind p k).capture = Program.bind p.capture (fun
      | .ok a => (k a).capture
      | .error e => .done (.error e)) := by
  induction p with
  | endWith outcome => cases outcome <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

/-- Await suspension with no conversion of a rejection to a normal value.
The caller decides whether it needs to capture the outcome. -/
theorem await_then {x : Value} {i : Nat}
    (ready : Runs δ h (prepareAwait r x) h₁ (.ok i)) (k : Value → Program α) :
    Suspends δ h (Program.bind (await r x) k) h₁ (.awaitAt i)
      (fun answer => Program.bind (.endWith answer) k) := by
  rw [split_await,Program.bind_assoc]
  exact after_normal ready .here

theorem await_capture_then {x : Value} {i : Nat}
    (ready : Runs δ h (prepareAwait r x) h₁ (.ok i)) (k : Outcome Value → Program α) :
    Suspends δ h (Program.bind (await r x).capture k) h₁ (.awaitAt i) k := by
  rw [split_await,capture_bind,Program.bind_assoc]
  exact after_normal ready.capture .here

/-- The continuation used by both for-of and for-await-of. It does
not read value on exhaustion, even if a return value was supplied. -/
def consumeResult (r : Realm) (v : Value) : Program (Option Value) := do
  let obj ← requireObject v
  if ← iteratorComplete r obj then return none
  return some (← iteratorValue obj)

theorem for_of {it : IteratorRecord} {x : Value} {out : Outcome (Option Value)}
    (next : Runs δ h (call it.nextMethod (.object it.iterator) []) h₁ (.ok x))
    (consumed : Runs δ h₁ (consumeResult r x) h₂ out) :
    Runs δ h (forNext r it .iterate) h₂ out :=
  Runs.bind_normal (k := consumeResult r) next consumed

def resumeForAwait (r : Realm) (answer : Outcome Value) : Program (Option Value) :=
  Program.bind (.endWith answer) (consumeResult r)

/-- The receiver is the iterator and the argument list is empty, even
if the caller eventually receives a rejection. -/
theorem for_await_of {it : IteratorRecord} {x : Value} {i : Nat}
    (next : Runs δ h (call it.nextMethod (.object it.iterator) []) h₁ (.ok x))
    (ready : Runs δ h₁ (prepareAwait r x) h₂ (.ok i)) :
    Suspends δ h (forNext r it (.asyncIterate (asyncIterationOps r))) h₂
      (.awaitAt i) (resumeForAwait r) :=
  after_normal (k := fun v => Program.bind (await r v) (consumeResult r)) next
    (await_then ready (consumeResult r))

def resource (obj fn : ObjectId) (async : Bool) : DisposableResource :=
  ⟨some obj,async,some fn,by simp⟩

def resumeDispose (r : Realm) (pending : Completion) (answer : Outcome Value) : Statement := do
  match answer with
  | .ok _ => return pending
  | .error e => disposalError r pending (← thrownValue r e)

/-- An arbitrary synchronous return (even a rejected Promise) is ignored. -/
theorem synchronous_disposal (r : Realm) {obj fn : ObjectId} {x : Value} {cell : Cell}
    (pending : Completion) (waitFor : Option AwaitOp)
    (live : h.objects fn = some {cell with callable := true})
    (cleanup : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.ok x)) :
    Runs δ h (disposeResources r [resource obj fn false] pending waitFor) h₁ (.ok pending) :=
  .step (.read live) (.step cleanup .done)

/-- Even if a supplied async disposer violates the interface and returns
a primitive, the language still passes that value to Await. -/
theorem asynchronous_disposal {obj fn : ObjectId} {x : Value} {cell : Cell} {i : Nat}
    (pending : Completion)
    (live : h.objects fn = some {cell with callable := true})
    (cleanup : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.ok x))
    (ready : Runs δ h₁ (prepareAwait r x) h₂ (.ok i)) :
    Suspends δ h (disposeResources r [resource obj fn true] pending (some (await r)))
      h₂ (.awaitAt i) (resumeDispose r pending) := by
  refine .step (.read live) (.step cleanup ?_)
  simp only [Program.bind, Program.done, Program.capture, resource, awaitValue, ↓reduceIte,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl, Program.bind_assoc]
  refine (show ∀ k : Outcome Value → Statement, k = resumeDispose r pending →
    Suspends δ h₁ (Program.bind (await r x).capture k) h₂ (.awaitAt i) (resumeDispose r pending) from
      fun _ eq => eq ▸ await_capture_then ready _) _ ?_
  funext answer
  cases answer with
  | ok _ => rfl
  | error e =>
    simp only [resumeDispose,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    apply congrArg (Program.bind (thrownValue r e))
    funext value
    exact Ecma262.Runtime.Program.bind_done (disposalError r pending value)

end Ecma262.Runtime.Interfaces
