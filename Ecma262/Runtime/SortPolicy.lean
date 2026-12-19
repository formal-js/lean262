module

public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime.Sort

def Permutation.identity (n : Nat) : Permutation n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def permute (items : List Value) (π : Permutation items.length) : List Value :=
  List.ofFn fun i => items.get (π.original i)

theorem permute_length (items : List Value) (π : Permutation items.length) :
    (permute items π).length = items.length := by simp [permute]

theorem permute_item (items : List Value) (π : Permutation items.length) (j : Fin items.length) :
    (permute items π)[(π.position j).val]'(by rw [permute_length]; exact (π.position j).isLt) =
      items.get j := by simp [permute,π.left]

abbrev Table := Value → Value → Number
def neg (n : Number) := n.lessThan .zero = some true
def pos (n : Number) := Number.zero.lessThan n = some true
def zero (n : Number) := n.isZero = true

/-- The algebraic requirements on a consistent comparator. The other two
requirements concern effects and return values of evaluations. -/
structure Laws (items : List Value) (f : Table) : Prop where
  number : ∀ a ∈ items, ∀ b ∈ items, f a b ≠ .nan
  reflexive : ∀ a ∈ items, zero (f a a)
  symmetric : ∀ a ∈ items, ∀ b ∈ items, zero (f a b) → zero (f b a)
  equalTrans : ∀ a ∈ items, ∀ b ∈ items, ∀ c ∈ items,
    zero (f a b) → zero (f b c) → zero (f a c)
  lessTrans : ∀ a ∈ items, ∀ b ∈ items, ∀ c ∈ items,
    neg (f a b) → neg (f b c) → neg (f a c)
  greaterTrans : ∀ a ∈ items, ∀ b ∈ items, ∀ c ∈ items,
    pos (f a b) → pos (f b c) → pos (f a c)

structure Stable (items : List Value) (f : Table) (π : Permutation items.length) : Prop where
  before : ∀ j k, neg (f (items.get j) (items.get k)) → π.position j < π.position k
  tied : ∀ j k, j < k → zero (f (items.get j) (items.get k)) → π.position j < π.position k

abbrev Comparison := Value → Value → Program Observation

def observedString (items : List Value) (history : List (Event items.length))
    (v : Value) (s : JSString) : Prop :=
  ∃ ev ∈ history, ∃ a b, ev.result.strings = some (a,b) ∧
    ((items.get ev.x = v ∧ a = s) ∨ (items.get ev.y = v ∧ b = s))

def variableStrings (items : List Value) (history : List (Event items.length)) : Prop :=
  ∃ v s t, observedString items history v s ∧ observedString items history v t ∧ s ≠ t

/-- Prototype membership uses [[GetPrototypeOf]], including exotic objects.
This side condition introduces no extra calls into the executed schedule. -/
inductive OnChain (δ : Dispatch) : Heap → ObjectId → ObjectId → Prop where
  | self : OnChain δ h obj obj
  | parent (get : Runs δ h (invoke obj .getProto) h₁ (.ok (some p)))
      (rest : OnChain δ h₁ p target) : OnChain δ h obj target

/- A write can be followed by a restoration. Inspect intermediate heaps,
descending into invoked methods, host calls, generators and the runtime
loop. Saving a frame does not execute its task. A driver executes only the
prefix up to its next yield, await or completion. -/
mutual
inductive Modified (δ : Dispatch) (target : ObjectId) :
    {α : Type} → Heap → Program α → Heap → Outcome α → Prop where
  | afterSave (fresh : h.generators g = none)
      (tail : Modified δ target (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) h' result) :
      Modified δ target h (.saveGenerator g ctx task k) h' result
  | inGeneratorFinish (found : h.generators g = some frame)
      (change : Modified δ target (h.beginGenerator g frame.context) (frame.resume input)
        h' (.ok result))
      (tail : Runs δ {h' with contexts := h.contexts} (k (.ok (.finish result))) h'' out) :
      Modified δ target h (.step (.driveGenerator g input) k) h'' out
  | inGeneratorPause (found : h.generators g = some frame)
      (change : ModifiedSuspends δ target (h.beginGenerator g frame.context) (frame.resume input)
        h' point resume)
      (stack : h'.contexts = ctx :: h.contexts)
      (tail : Runs δ (h'.pauseGenerator g h.contexts ⟨ctx,resume⟩ point)
        (k (.ok (.paused point))) h'' out) :
      Modified δ target h (.step (.driveGenerator g input) k) h'' out
  | changed (cmd : Executes δ h op h' response)
      (different : h.objects target ≠ h'.objects target)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step op k) h'' result
  | inMethod (found : h.objects obj = some cell) (body : δ.body h.contexts obj cell m = some p)
      (change : Modified δ target h p h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.invoke obj m) k) h'' result
  | inResizeBuffer (change : Modified δ target h (δ.host.resizeBuffer o n) h' response)
      (allowed : BufferHook.Resize o n h h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.resizeBuffer o n) k) h'' result
  | inGrowBuffer (change : Modified δ target h (δ.host.growBuffer o n) next response)
      (allowed : BufferHook.Grow δ.host.agent.littleEndian o n h next response h')
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.growBuffer o n) k) h'' result
  | inHost (change : Modified δ target h (δ.host.ensure o) h' response)
      (consistent : response.isOk = δ.host.allows o) (valid : Host.normalOrThrow response = true)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.hostEnsure o) k) h'' result
  | inMakeCallback (change : Modified δ target h (δ.host.makeJobCallback fn) h' (.ok data))
      (tail : Runs δ h' (k (.ok data)) h'' result) :
      Modified δ target h (.step (.makeJobCallback fn) k) h'' result
  | inEnterCallback (change : Modified δ target h (δ.host.enterJobCallback cb recv args) h' (.ok saved))
      (tail : Runs δ h' (k (.ok saved)) h'' result) :
      Modified δ target h (.step (.enterJobCallback cb recv args) k) h'' result
  | inLeaveCallback (change : Modified δ target h
        (δ.host.leaveJobCallback cb recv args saved out) h' (.ok ()))
      (tail : Runs δ h' (k (.ok ())) h'' result) :
      Modified δ target h (.step (.leaveJobCallback cb recv args saved out) k) h'' result
  | inDebugger (change : Modified δ target h δ.host.debugAction h' (.ok out))
      (tail : Runs δ h' (k (.ok out)) h'' result) :
      Modified δ target h (.step .debugAction k) h'' result
  | inCompile (change : Modified δ target h (δ.host.ensureCompile request) h' response)
      (valid : Host.normalOrThrow response = true)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.ensureCompile request) k) h'' result
  | inModuleLoad (change : Modified δ target h
      (δ.host.loadImportedModule ref req hostDefined) h' (.ok answer))
      (tail : Runs δ h' (k (.ok answer)) h'' result) :
      Modified δ target h (.step (.hostLoadImportedModule ref req hostDefined) k) h'' result
  | inGetMeta (change : Modified δ target h (δ.host.getImportMetaProperties m) h' (.ok pairs))
      (tail : Runs δ h' (k (.ok pairs)) h'' result) :
      Modified δ target h (.step (.getImportMetaProperties m) k) h'' result
  | inFinalizeMeta (change : Modified δ target h (δ.host.finalizeImportMeta obj m) h' (.ok ()))
      (tail : Runs δ h' (k (.ok ())) h'' result) :
      Modified δ target h (.step (.finalizeImportMeta obj m) k) h'' result
  | inSynthetic (defined : δ.host.syntheticSteps steps m = some p)
      (change : Modified δ target h p h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.syntheticSteps steps m) k) h'' result
  | inEval (defined : δ.eval r v strict = some p)
      (change : Modified δ target h p h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.step (.directEval r v strict) k) h'' result
  | later (cmd : Executes δ h op h' response)
      (tail : Modified δ target h' (k response) h'' result) :
      Modified δ target h (.step op k) h'' result
  | inLoop (loop : ModifiedLoop δ target h state body h' response)
      (tail : Runs δ h' (k response) h'' result) :
      Modified δ target h (.loop state body k) h'' result
  | afterLoop (loop : Repeats δ h state body h' response)
      (tail : Modified δ target h' (k response) h'' result) :
      Modified δ target h (.loop state body k) h'' result
  | inAsync (change : ModifiedAsync δ target h ctx cap task h')
      (tail : Runs δ h' (k (.ok ())) h'' result) :
      Modified δ target h (.startAsync ctx cap task k) h'' result
  | afterAsync (run : AsyncRun δ h ctx cap task h')
      (tail : Modified δ target h' (k (.ok ())) h'' result) :
      Modified δ target h (.startAsync ctx cap task k) h'' result
  | inResume (found : h.suspensions i = some s)
      (change : ModifiedAsync δ target {h with suspensions := fun j => if j = i then none else h.suspensions j}
        s.context s.capability (s.resume response) h')
      (tail : Runs δ h' (k (.ok ())) h'' result) :
      Modified δ target h (.step (.resumeAsync i response) k) h'' result
inductive ModifiedLoop (δ : Dispatch) (target : ObjectId) :
    {σ β : Type} → Heap → σ → (σ → Program (σ ⊕ β)) → Heap → Outcome β → Prop where
  | stop (step : Modified δ target h (body s) h' (.ok (.inr v))) :
      ModifiedLoop δ target h s body h' (.ok v)
  | abrupt (step : Modified δ target h (body s) h' (.error err)) :
      ModifiedLoop δ target h s body h' (.error err)
  | first (step : Modified δ target h (body s) h' (.ok (.inl next)))
      (tail : Repeats δ h' next body h'' result) :
      ModifiedLoop δ target h s body h'' result
  | tailChange (step : Runs δ h (body s) h' (.ok (.inl next)))
      (tail : ModifiedLoop δ target h' next body h'' result) :
      ModifiedLoop δ target h s body h'' result
inductive ModifiedAsync (δ : Dispatch) (target : ObjectId) :
    Heap → ExecutionContext → PromiseCapability → Program Completion → Heap → Prop where
  | body (run : Modified δ target {h with contexts := ctx :: h.contexts} task h' (.ok result))
      (settled : Runs δ {h' with contexts := h.contexts} (asyncSettlement cap result) h'' (.ok value)) :
      ModifiedAsync δ target h ctx cap task h''
  | settle (run : Runs δ {h with contexts := ctx :: h.contexts} task h' (.ok result))
      (settled : Modified δ target {h' with contexts := h.contexts}
        (asyncSettlement cap result) h'' (.ok value)) :
      ModifiedAsync δ target h ctx cap task h''
  | suspend (run : ModifiedSuspends δ target {h with contexts := ctx :: h.contexts} task h' (.awaitAt i) resume)
      (top : h'.contexts = suspended :: h.contexts) (fresh : h'.suspensions i = none) :
      ModifiedAsync δ target h ctx cap task
        {h' with contexts := h.contexts, suspensions := fun j =>
          if j = i then some ⟨suspended,cap,resume⟩ else h'.suspensions j}
inductive ModifiedSuspends (δ : Dispatch) (target : ObjectId) :
    {α : Type} → Heap → Program α → Heap → SuspensionPoint → (Outcome Value → Program α) → Prop where
  | saved (fresh : h.generators g = none)
      (tail : ModifiedSuspends δ target (h.storeFrame g (some ⟨ctx,fun _ => task⟩))
        (k (.ok ())) h' point resume) :
      ModifiedSuspends δ target h (.saveGenerator g ctx task k) h' point resume
  | command (change : Modified δ target h (Program.issue op) h' response)
      (tail : Suspends δ h' (k response) h'' i resume) :
      ModifiedSuspends δ target h (.step op k) h'' i resume
  | afterCommand (cmd : Executes δ h op h' response)
      (tail : ModifiedSuspends δ target h' (k response) h'' i resume) :
      ModifiedSuspends δ target h (.step op k) h'' i resume
  | nested (start : ModifiedAsync δ target h ctx cap task h')
      (tail : Suspends δ h' (k (.ok ())) h'' i resume) :
      ModifiedSuspends δ target h (.startAsync ctx cap task k) h'' i resume
  | afterNested (start : AsyncRun δ h ctx cap task h')
      (tail : ModifiedSuspends δ target h' (k (.ok ())) h'' i resume) :
      ModifiedSuspends δ target h (.startAsync ctx cap task k) h'' i resume
  | beforeWait (steps : ModifiedLoop δ target h state body h' response)
      (tail : Suspends δ h' (k response) h'' i resume) :
      ModifiedSuspends δ target h (.loop state body k) h'' i resume
  | pastLoop (steps : Repeats δ h state body h' response)
      (tail : ModifiedSuspends δ target h' (k response) h'' i resume) :
      ModifiedSuspends δ target h (.loop state body k) h'' i resume
  | duringLoop (part : ModifiedSuspends δ target h (body state) h' i resume) :
      ModifiedSuspends δ target h (.loop state body k) h' i
        (fun value => resumeLoop (resume value) body k)
  | earlier (part : Modified δ target h (body state) h' (.ok (.inl state')))
      (tail : Suspends δ h' (.loop state' body k) h'' i resume) :
      ModifiedSuspends δ target h (.loop state body k) h'' i resume
  | following (part : Runs δ h (body state) h' (.ok (.inl state')))
      (tail : ModifiedSuspends δ target h' (.loop state' body k) h'' i resume) :
      ModifiedSuspends δ target h (.loop state body k) h'' i resume
end

/-- All heaps reached after any finite sequence of successful comparisons
on this input. These quantify the "always" requirement independently of the
particular sequence the implementation used. -/
inductive Reachable (δ : Dispatch) (cmp : Comparison) (items : List Value) (start : Heap) :
    Heap → Prop where
  | initial : Reachable δ cmp items start start
  | next (prior : Reachable δ cmp items start h) (xIn : x ∈ items) (yIn : y ∈ items)
      (run : Runs δ h (cmp x y) h' (.ok result)) : Reachable δ cmp items start h'

structure Compatible (δ : Dispatch) (obj : ObjectId) (cmp : Comparison) (items : List Value)
    (start : Heap) (f : Table) : Prop where
  laws : Laws items f
  returns : ∀ h, Reachable δ cmp items start h → ∀ x ∈ items, ∀ y ∈ items,
    ∀ h' result, Runs δ h (cmp x y) h' result →
      ∃ obs, result = .ok obs ∧ obs.number = f x y
  preserves : ∀ h, Reachable δ cmp items start h → ∀ x ∈ items, ∀ y ∈ items,
    ∀ target, OnChain δ h obj target → ∀ h' result, ¬Modified δ target h (cmp x y) h' result

structure Consistent (δ : Dispatch) (obj : ObjectId) (cmp : Comparison) (items : List Value)
    (start : Heap) (f : Table) : Prop extends Compatible δ obj cmp items start f where
  total : ∀ h, Reachable δ cmp items start h → ∀ x ∈ items, ∀ y ∈ items,
    ∃ h' result, Runs δ h (cmp x y) h' (.ok result)

/-- Absence of a derivation for an unimplemented runtime operation does not
license arbitrary output. Inconsistency must rule out every compatible table.
A consistent result additionally establishes that every pair can be compared. -/
inductive Allowed (δ : Dispatch) (obj : ObjectId) (cmp : Comparison) (items : List Value)
    (start : Heap) (defaultArray : Bool) (history : List (Event items.length)) (π : Permutation items.length) : Prop where
  | stable (consistent : Consistent δ obj cmp items start f) (ordered : Stable items f π) :
      Allowed δ obj cmp items start defaultArray history π
  | inconsistent (conflict : ¬∃ f, Compatible δ obj cmp items start f) :
      Allowed δ obj cmp items start defaultArray history π
  | changing (usesDefault : defaultArray = true) (varies : variableStrings items history) :
      Allowed δ obj cmp items start defaultArray history π
  /-- A partial interpreter can leave comparisons outside the actual trace
  unresolved. In this case require the ordering for *every* compatible
  completion. No missing comparison is evidence of inconsistency. -/
  | partialTable (possible : ∃ f, Compatible δ obj cmp items start f)
      (incomplete : ¬∃ f, Consistent δ obj cmp items start f)
      (ordered : ∀ f, Compatible δ obj cmp items start f → Stable items f π) :
      Allowed δ obj cmp items start defaultArray history π

end Ecma262.Runtime.Sort
