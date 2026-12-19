module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.Recording

universe u

/-- Record the actual pre-state, command, post-state and completion of
each leaf. A waiter additionally exposes the cluster immediately before
its own step, after any intervening foreign steps. -/
abbrev Emitter (Event : Type u) :=
  {α : Type} → Heap → Command α → Heap → Outcome α → Option Memory.Waiters.State → List Event

/-- The remaining command rules either recursively execute a program,
expand to smaller commands, or expose foreign waiter interference. None
of those may be treated as an unobserved primitive. -/
def leaf : {α : Type} → Command α → Bool
  | _, .makeJobCallback .. | _, .enterJobCallback .. | _, .leaveJobCallback ..
  | _, .driveGenerator .. | _, .resumeAsync .. | _, .waiter .. | _, .resumeWait ..
  | _, .debugAction | _, .ensureCompile .. | _, .directEval ..
  | _, .resizeBuffer .. | _, .growBuffer .. | _, .hostEnsure ..
  | _, .hostLoadImportedModule .. | _, .getImportMetaProperties ..
  | _, .finalizeImportMeta .. | _, .syntheticSteps .. | _, .invoke .. => false
  | _, _ => true

/- Logs are indices of the judgments. Prop proof irrelevance means that
two derivations with identical endpoints cannot be distinguished by
indexing the log with a proof of Runtime.Runs. The extra index instead
records one whole derivation, without combining incompatible choices from
separate runs. No command effects are added by the observer. -/
mutual
inductive Runs {Event : Type u} (emit : Emitter Event) (δ : Dispatch) :
    {α : Type} → Heap → Program α → Heap → Outcome α → List Event → Prop
  | saveGenerator (fresh : h.generators g = none)
      (tail : Runs @emit δ (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) h' result xs) :
      Runs @emit δ h (.saveGenerator g ctx task k) h' result xs
  | startAsync (start : AsyncRun @emit δ h ctx cap task h' xs)
      (tail : Runs @emit δ h' (k (.ok ())) h'' result ys) :
      Runs @emit δ h (.startAsync ctx cap task k) h'' result (xs ++ ys)
  | done : Runs @emit δ h (.endWith result) h result []
  | step (cmd : Executes @emit δ h op h' response xs)
      (tail : Runs @emit δ h' (k response) h'' result ys) :
      Runs @emit δ h (.step op k) h'' result (xs ++ ys)
  | loop (steps : Repeats @emit δ h state body h' response xs)
      (tail : Runs @emit δ h' (k response) h'' result ys) :
      Runs @emit δ h (.loop state body k) h'' result (xs ++ ys)

inductive Repeats {Event : Type u} (emit : Emitter Event) (δ : Dispatch) :
    {σ β : Type} → Heap → σ → (σ → Program (σ ⊕ β)) → Heap → Outcome β → List Event → Prop
  | stop (step : Runs @emit δ h (body s) h' (.ok (.inr result)) xs) :
      Repeats @emit δ h s body h' (.ok result) xs
  | abrupt (step : Runs @emit δ h (body s) h' (.error err) xs) :
      Repeats @emit δ h s body h' (.error err) xs
  | more (step : Runs @emit δ h (body s) h' (.ok (.inl next)) xs)
      (tail : Repeats @emit δ h' next body h'' result ys) :
      Repeats @emit δ h s body h'' result (xs ++ ys)

inductive Suspends {Event : Type u} (emit : Emitter Event) (δ : Dispatch) :
    {α : Type} → Heap → Program α → Heap → SuspensionPoint →
    (Outcome Value → Program α) → List Event → Prop
  | here : Suspends @emit δ h (.step (.suspendAt i) k) h (.awaitAt i) k []
  | yielded : Suspends @emit δ h (.step (.yieldValue v) k) h (.yielding v) k []
  | saveGenerator (fresh : h.generators g = none)
      (tail : Suspends @emit δ (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) h' i resume xs) :
      Suspends @emit δ h (.saveGenerator g ctx task k) h' i resume xs
  | step (cmd : Executes @emit δ h op h' response xs)
      (tail : Suspends @emit δ h' (k response) h'' i resume ys) :
      Suspends @emit δ h (.step op k) h'' i resume (xs ++ ys)
  | nested (start : AsyncRun @emit δ h ctx cap task h' xs)
      (tail : Suspends @emit δ h' (k (.ok ())) h'' i resume ys) :
      Suspends @emit δ h (.startAsync ctx cap task k) h'' i resume (xs ++ ys)
  | afterLoop (steps : Repeats @emit δ h state body h' response xs)
      (tail : Suspends @emit δ h' (k response) h'' i resume ys) :
      Suspends @emit δ h (.loop state body k) h'' i resume (xs ++ ys)
  | inLoop (part : Suspends @emit δ h (body state) h' i resume xs) :
      Suspends @emit δ h (.loop state body k) h' i (fun value => resumeLoop (resume value) body k) xs
  | nextIteration (part : Runs @emit δ h (body state) h' (.ok (.inl state')) xs)
      (tail : Suspends @emit δ h' (.loop state' body k) h'' i resume ys) :
      Suspends @emit δ h (.loop state body k) h'' i resume (xs ++ ys)

inductive AsyncRun {Event : Type u} (emit : Emitter Event) (δ : Dispatch) :
    Heap → ExecutionContext → PromiseCapability → Program Completion → Heap → List Event → Prop
  | finish (run : Runs @emit δ {h with contexts := ctx :: h.contexts} body h' (.ok result) xs)
      (settled : Runs @emit δ {h' with contexts := h.contexts} (asyncSettlement cap result) h'' (.ok value) ys) :
      AsyncRun @emit δ h ctx cap body h'' (xs ++ ys)
  | wait (run : Suspends @emit δ {h with contexts := ctx :: h.contexts} body h' (.awaitAt i) resume xs)
      (top : h'.contexts = suspended :: h.contexts) (fresh : h'.suspensions i = none) :
      AsyncRun @emit δ h ctx cap body
        {h' with contexts := h.contexts, suspensions := fun j =>
          if j = i then some ⟨suspended,cap,resume⟩ else h'.suspensions j} xs

inductive Executes {Event : Type u} (emit : Emitter Event) (δ : Dispatch) :
    {α : Type} → Heap → Command α → Heap → Outcome α → List Event → Prop
  | leaf (direct : Recording.leaf op = true) (cmd : Runtime.Executes δ h op f out) :
      Executes @emit δ h op f out (emit h op f out none)
  | waiter (others : Memory.Waiters.Access δ.host.isolatedWaiters δ.host.agentSignifier op h.waiters before)
      (step : Memory.Waiters.Step δ.host.agentSignifier h.memoryEvents.length
        δ.host.agentCanSuspend before op after out flag) :
      Executes @emit δ h (.waiter op)
        {h with waiters := after, memoryEvents :=
          if flag then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents} (.ok out)
        (emit h (.waiter op) {h with waiters := after, memoryEvents :=
          if flag then h.memoryEvents ++ [⟨.synchronize,[]⟩] else h.memoryEvents} (.ok out) (some before))
  | resumeNotified (resume : Executes @emit δ h (.waiter (.resume k w none)) h' (.ok result) xs) :
      Executes @emit δ h (.resumeWait k w) h' (.ok result) xs
  | resumeTimeout (time : Executes @emit δ h .now h₁ (.ok now) xs)
      (resume : Executes @emit δ h₁ (.waiter (.resume k w (some now.val))) h' (.ok result) ys) :
      Executes @emit δ h (.resumeWait k w) h' (.ok result) (xs ++ ys)
  | makeJobCallback (run : Runs @emit δ h (δ.host.makeJobCallback fn) h' (.ok token) xs) :
      Executes @emit δ h (.makeJobCallback fn) h' (.ok token) xs
  | enterJobCallback (run : Runs @emit δ h (δ.host.enterJobCallback cb recv args) h' (.ok saved) xs) :
      Executes @emit δ h (.enterJobCallback cb recv args) h' (.ok saved) xs
  | leaveJobCallback (run : Runs @emit δ h (δ.host.leaveJobCallback cb recv args saved out) h' (.ok ()) xs) :
      Executes @emit δ h (.leaveJobCallback cb recv args saved out) h' (.ok ()) xs
  | generatorFinish (found : h.generators g = some frame)
      (run : Runs @emit δ (h.beginGenerator g frame.context) (frame.resume input) h' (.ok result) xs) :
      Executes @emit δ h (.driveGenerator g input) {h' with contexts := h.contexts} (.ok (.finish result)) xs
  | generatorPause (found : h.generators g = some frame)
      (run : Suspends @emit δ (h.beginGenerator g frame.context) (frame.resume input) h' point resume xs)
      (stack : h'.contexts = ctx :: h.contexts) :
      Executes @emit δ h (.driveGenerator g input)
        (h'.pauseGenerator g h.contexts ⟨ctx,resume⟩ point) (.ok (.paused point)) xs
  | resumeAsync (found : h.suspensions i = some s)
      (run : AsyncRun @emit δ {h with suspensions := fun j => if j = i then none else h.suspensions j}
        s.context s.capability (s.resume response) h' xs) :
      Executes @emit δ h (.resumeAsync i response) h' (.ok ()) xs
  | debugAction (run : Runs @emit δ h δ.host.debugAction h' (.ok out) xs) :
      Executes @emit δ h .debugAction h' (.ok out) xs
  | ensureCompile (run : Runs @emit δ h (δ.host.ensureCompile request) h' result xs)
      (valid : Host.normalOrThrow result = true) :
      Executes @emit δ h (.ensureCompile request) h' result xs
  | directEval (defined : δ.eval r v strict = some body) (run : Runs @emit δ h body h' result xs) :
      Executes @emit δ h (.directEval r v strict) h' result xs
  | resizeBuffer (run : Runs @emit δ h (δ.host.resizeBuffer o n) h' out xs)
      (allowed : BufferHook.Resize o n h h' out) :
      Executes @emit δ h (.resizeBuffer o n) h' out xs
  | growBuffer (run : Runs @emit δ h (δ.host.growBuffer o n) next out xs)
      (allowed : BufferHook.Grow δ.host.agent.littleEndian o n h next out h') :
      Executes @emit δ h (.growBuffer o n) h' out xs
  | hostEnsure (run : Runs @emit δ h (δ.host.ensure o) h' result xs)
      (consistent : result.isOk = δ.host.allows o) (valid : Host.normalOrThrow result = true) :
      Executes @emit δ h (.hostEnsure o) h' result xs
  | hostLoadImportedModule (run : Runs @emit δ h (δ.host.loadImportedModule ref req hostDefined)
      h' (.ok answer) xs) :
      Executes @emit δ h (.hostLoadImportedModule ref req hostDefined) h' (.ok answer) xs
  | getImportMetaProperties (run : Runs @emit δ h (δ.host.getImportMetaProperties m) h' (.ok pairs) xs) :
      Executes @emit δ h (.getImportMetaProperties m) h' (.ok pairs) xs
  | finalizeImportMeta (run : Runs @emit δ h (δ.host.finalizeImportMeta obj m) h' (.ok ()) xs) :
      Executes @emit δ h (.finalizeImportMeta obj m) h' (.ok ()) xs
  | syntheticSteps (found : δ.host.syntheticSteps steps m = some p) (run : Runs @emit δ h p h' result xs) :
      Executes @emit δ h (.syntheticSteps steps m) h' result xs
  | invoke (existsCell : h.objects o = some c) (method : δ.body h.contexts o c m = some body)
      (run : Runs @emit δ h body h' result xs) : Executes @emit δ h (.invoke o m) h' result xs
end

end Ecma262.Runtime.Recording
