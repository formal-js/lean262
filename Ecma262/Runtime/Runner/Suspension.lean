module

public import Ecma262.Runtime.Runner.Index

@[expose] public section

namespace Ecma262.Runtime.Runner
namespace Segment
open Indexed

inductive Result (δ : Dispatch) (h : Heap) (p : Program α) where
  | done (after : Heap) (s : Supply) (out : Outcome α)
      (proof : Runs δ h p after out) (same : after.contexts.tail = h.contexts.tail) (changes : Delta h after)
  | pause (after : Heap) (s : Supply) (point : SuspensionPoint) (resume : Outcome Value → Program α)
      (proof : Suspends δ h p after point resume) (same : after.contexts.tail = h.contexts.tail) (changes : Delta h after)

abbrev ReadSegment (δ : Dispatch) :=
  {α : Type} → Supply → (h : Heap) → (p : Program α) → Except String (Result δ h p)

structure Returned (δ : Dispatch) (h : Heap) (p : Program α) where
  heap : Heap
  next : Supply
  result : Outcome α
  proof : Runs δ h p heap result
  same : heap.contexts.tail = h.contexts.tail
  changes : Delta h heap

/-- Discharge callee runs with the unrestricted evaluator. Each return
from a frame restores its immediate caller by withContext_restores. -/
def framed {δ : Dispatch} (go : ReadSegment δ) (run : Evaluate δ)
    (s : Supply) (h : Heap) : {α : Type} → {p : Program α} → Frame p → Except String (Returned δ h p)
  | _, _, .localRun body => do
    match ← go s h body with
    | .done _ ns _ proof same changes => return ⟨_,ns,_,proof,same,changes⟩
    | .pause .. => throw "internal method did not return"
  | _, _, .enter ctx body => do
    let a ← run s {h with contexts := ctx :: h.contexts} body
    let restored := withContext_restores δ h a.heap ctx body a.result a.proof
    return ⟨_,a.next,_,restored,rfl,.reset _ _⟩
  | _, _, .capture first => do
    let a ← framed go run s h first
    return ⟨_,a.next,_,a.proof.capture,a.same,a.changes⟩
  | _, _, .bind first next => do
    let ⟨mid,ns,out,proof,same,changes⟩ ← framed go run s h first
    match out, proof with
    | .error _, fail => return ⟨_,ns,_,fail.bind_abrupt,same,changes⟩
    | .ok x, ok =>
      let b ← framed go run ns mid (next x)
      return ⟨_,b.next,_,ok.bind_normal b.proof,b.same.trans same,changes.append b.changes⟩
termination_by structural _ _ f => f

theorem moreLoop {body : σ → Program (σ ⊕ β)}
    (step : Runs δ h (body state) h' (.ok (.inl another)))
    (rest : Runs δ h' (.loop another body k) h'' result) :
    Runs δ h (.loop state body k) h'' result := by
  cases rest with
  | loop steps tail => exact .loop (.more step steps) tail

def nextStep {δ : Dispatch} (go : ReadSegment δ) {cmd : Command β}
    (k : Outcome β → Program α) (s : Supply)
    (exec : Executes δ h cmd mid reply) (same : mid.contexts.tail = h.contexts.tail) (prior : Delta h mid) :
    Except String (Result δ h (.step cmd k)) := do
  match ← go s mid (k reply) with
  | .done _ s out proof stack changes => return .done _ s out (.step exec proof) (stack.trans same) (prior.append changes)
  | .pause _ s point resume proof stack changes =>
    return .pause _ s point resume (.step exec proof) (stack.trans same) (prior.append changes)

def afterLoop {δ : Dispatch} (go : ReadSegment δ) (k : Outcome β → Program α) (s : Supply)
    (steps : Repeats δ h state body mid reply) (same : mid.contexts.tail = h.contexts.tail) (prior : Delta h mid) :
    Except String (Result δ h (.loop state body k)) := do
  match ← go s mid (k reply) with
  | .done _ s out proof stack changes => return .done _ s out (.loop steps proof) (stack.trans same) (prior.append changes)
  | .pause _ s point resume proof stack changes =>
    return .pause _ s point resume (.afterLoop steps proof) (stack.trans same) (prior.append changes)

def loopStep {δ : Dispatch} (go : ReadSegment δ) (s : Supply) (h : Heap)
    (state : σ) (body : σ → Program (σ ⊕ β)) (k : Outcome β → Program α) :
    Except String (Result δ h (.loop state body k)) := do
  match ← go s h (body state) with
  | .pause _ ns point _ proof stack changes =>
    return .pause _ ns point _ (.inLoop proof) stack changes
  | .done mid ns out proof same changes =>
    match out, proof with
    | .error _, abrupt => afterLoop go k ns (.abrupt abrupt) same changes
    | .ok (.inr _), done => afterLoop go k ns (.stop done) same changes
    | .ok (.inl another), more =>
      match ← go ns mid (.loop another body k) with
      | .done _ ns out finished stack rest =>
        return .done _ ns out (moreLoop more finished) (stack.trans same) (changes.append rest)
      | .pause _ ns point resume paused stack rest =>
        return .pause _ ns point resume (.nextIteration more paused) (stack.trans same) (changes.append rest)

/-- A host action executed inside a suspended body must itself return,
and preserve the caller's actual context stack. The host program can
still allocate objects, record imports and update other heap state. -/
def hookStep {δ : Dispatch} (go : ReadSegment δ) (s : Supply) (h : Heap)
    (cmd : Command β) (k : Outcome β → Program α) (p : Program β)
    (lift : ∀ {after x}, Runs δ h p after (.ok x) → Executes δ h cmd after (.ok x)) :
    Except String (Result δ h (.step cmd k)) := do
  match ← go s h p with
  | .done _ next (.ok _) proof same changes => nextStep go k next (lift proof) same changes
  | .done _ _ (.error _) _ _ _ => throw "host action completed abruptly"
  | .pause .. => throw "host action suspended"

def read (δ : Dispatch) (frames : Frames δ) (run : Evaluate δ) : Nat → ReadSegment δ
  | 0, _, _, _, _ => .error "suspension search exhausted"
  | _+1, _, s, h, .endWith result => .ok (.done h s result .done rfl .empty)
  | _+1, _, s, h, .step (.suspendAt i) k => .ok (.pause h s (.awaitAt i) k .here rfl .empty)
  | _+1, _, s, h, .step (.yieldValue v) k => .ok (.pause h s (.yielding v) k .yielded rfl .empty)
  | fuel+1, _, s, h, .step (.invoke o m) k =>
    match live : h.objects o with
    | none => .error "missing method receiver"
    | some c =>
      match frames.method h.contexts o c m with
      | some f => do
        let a ← framed (read δ frames run fuel) run s h f.frame
        nextStep (read δ frames run fuel) k a.next (.invoke live f.defined a.proof) a.same a.changes
      | none =>
        match body : δ.body h.contexts o c m with
        | none => .error "missing method body"
        | some p => do
          match ← read δ frames run fuel s h p with
          | .done _ ns _ proof same changes =>
            nextStep (read δ frames run fuel) k ns (.invoke live body proof) same changes
          | .pause .. => throw "internal method did not return"
  | fuel+1, _, s, h, .step (.directEval r v strict) k => do
    let some f := frames.eval r v strict | throw "missing direct eval context certificate"
    let a ← framed (read δ frames run fuel) run s h f.frame
    nextStep (read δ frames run fuel) k a.next (.directEval f.defined a.proof) a.same a.changes
  | fuel+1, _, s, h, .step (.ensureCompile request) k => do
    let a ← framed (read δ frames run fuel) run s h (.localRun (δ.host.ensureCompile request))
    if valid : Host.normalOrThrow a.result then
      nextStep (read δ frames run fuel) k a.next (.ensureCompile a.proof valid) a.same a.changes
    else throw "invalid completion from HostEnsureCanCompileStrings"
  | fuel+1, _, s, h, .step (.hostEnsure o) k => do
    let a ← framed (read δ frames run fuel) run s h (.localRun (δ.host.ensure o))
    if valid : Host.normalOrThrow a.result then
      if ok : a.result.isOk = δ.host.allows o then
        nextStep (read δ frames run fuel) k a.next (.hostEnsure a.proof ok valid) a.same a.changes
      else throw "inconsistent host policy"
    else throw "invalid completion from HostEnsureCanAddPrivateElement"
  | fuel+1, _, s, h, .step (.hostLoadImportedModule ref request data) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.loadImportedModule ref request data) (fun p => .hostLoadImportedModule p)
  | fuel+1, _, s, h, .step (.getImportMetaProperties m) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.getImportMetaProperties m) (fun p => .getImportMetaProperties p)
  | fuel+1, _, s, h, .step (.finalizeImportMeta obj m) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.finalizeImportMeta obj m) (fun p => .finalizeImportMeta p)
  | fuel+1, _, s, h, .step (.makeJobCallback fn) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.makeJobCallback fn) (fun p => .makeJobCallback p)
  | fuel+1, _, s, h, .step (.enterJobCallback cb recv args) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.enterJobCallback cb recv args) (fun p => .enterJobCallback p)
  | fuel+1, _, s, h, .step (.leaveJobCallback cb recv args saved out) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.leaveJobCallback cb recv args saved out) (fun p => .leaveJobCallback p)
  | fuel+1, _, s, h, .step (.debugAction) k =>
    hookStep (read δ frames run fuel) s h _ k (δ.host.debugAction) (fun p => .debugAction p)
  | fuel+1, _, s, h, .step cmd k => do
    if ok : localStep cmd = true then
      let a ← command δ run s h cmd
      nextStep (read δ frames run fuel) k a.next a.proof (stable ok a.proof) (.localChange ok a.proof)
    else throw "missing context stack preservation proof"
  | fuel+1, _, s, h, .loop state body k => loopStep (read δ frames run fuel) s h state body k
  | fuel+1, _, s, h, .saveGenerator g ctx task k =>
    match free : h.generators g with
    | some _ => .error "generator continuation already present"
    | none => do
      match ← read δ frames run fuel s (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (k (.ok ())) with
      | .done _ ns out proof same changes =>
        return .done _ ns out (.saveGenerator free proof) same
          ((Delta.save h g _).append changes)
      | .pause _ ns point resume proof same changes =>
        return .pause _ ns point resume (.saveGenerator free proof) same
          ((Delta.save h g _).append changes)
  | _+1, _, _, _, .startAsync .. => .error "nested async stack proof needed"


structure Driven (δ : Dispatch) (h : Heap) (g : ObjectId) (input : Outcome Value)
    extends Answer (Executes δ h (.driveGenerator g input)) where
  changes : Delta h heap

def driveTracked (δ : Dispatch) (frames : Frames δ) (run : Evaluate δ) (fuel : Nat) (s : Supply) (h : Heap)
    (g : ObjectId) (input : Outcome Value) : Except String (Driven δ h g input) :=
  match found : h.generators g with
  | none => .error "missing generator frame"
  | some frame => do
    let start := h.beginGenerator g frame.context
    let body := frame.resume input
    match read δ frames run fuel s start body with
    | .ok (.pause mid ns _point _resume proof same changes) =>
      match live : mid.contexts with
      | [] => throw "missing suspended generator context"
      | ctx :: _ =>
        have stack : mid.contexts = ctx :: h.contexts := by
          rw [live] at same
          exact live.trans (congrArg (ctx :: ·) same)
        return ⟨⟨_,_,ns,.generatorPause found proof stack⟩,
          ((Delta.enter h g frame.context).append changes).append
            (.pause mid g h.contexts ⟨ctx,_resume⟩ _point)⟩
    | .ok (.done _ ns out proof _ changes) =>
      match out, proof with
      | .ok _, finish => return ⟨⟨_,_,ns,.generatorFinish found finish⟩,
          ((Delta.enter h g frame.context).append changes).append (.restore _ h.contexts)⟩
      | .error _, _ => throw "generator did not return a completion"
    | .error why =>
      -- Runs finishing without suspension may change the stack internally.
      match run s start body with
      | .ok ⟨_,.ok _,ns,proof⟩ => return ⟨⟨_,_,ns,.generatorFinish found proof⟩,.reset _ _⟩
      | _ => throw why

def drive (δ : Dispatch) (frames : Frames δ) (run : Evaluate δ) (fuel : Nat) (s : Supply) (h : Heap)
    (g : ObjectId) (input : Outcome Value) : Search (Executes δ h (.driveGenerator g input)) :=
  (driveTracked δ frames run fuel s h g input).map Driven.toAnswer

structure Started (δ : Dispatch) (h : Heap) (ctx : ExecutionContext)
    (cap : PromiseCapability) (body : Program Completion) where
  heap : Heap
  next : Supply
  proof : AsyncRun δ h ctx cap body heap

def start (δ : Dispatch) (frames : Frames δ) (run : Evaluate δ) (fuel : Nat) (s : Supply) (h : Heap)
    (ctx : ExecutionContext) (cap : PromiseCapability) (body : Program Completion) :
    Except String (Started δ h ctx cap body) := do
  let initial := {h with contexts := ctx :: h.contexts}
  match read δ frames run fuel s initial body with
  | .ok (.pause mid ns (.awaitAt i) _resume proof same _) =>
    match live : mid.contexts with
    | [] => throw "missing suspended async context"
    | suspended :: _ =>
      have stack : mid.contexts = suspended :: h.contexts := by
        rw [live] at same
        exact live.trans (congrArg (suspended :: ·) same)
      match fresh : mid.suspensions i with
      | none => return ⟨_,ns,.wait proof stack fresh⟩
      | some _ => throw "occupied async suspension"
  | .ok (.pause _ _ (.yielding _) _ _ _ _) => throw "yield outside generator"
  | _ =>
    let ⟨mid,out,ns,proof⟩ ← run s initial body
    match out, proof with
    | .error _, _ => throw "async body did not return a completion"
    | .ok result, ok =>
      let ⟨_,final,next,settled⟩ ← run ns {mid with contexts := h.contexts} (asyncSettlement cap result)
      match final, settled with
      | .error _, _ => throw "async settlement did not return"
      | .ok _, done => return ⟨_,next,.finish ok done⟩

def dispatch (δ : Dispatch) (frames : Frames δ) (run : Evaluate δ) (fuel : Nat) (s : Supply) (h : Heap) :
    {α : Type} → (cmd : Command α) → Search (Executes δ h cmd)
  | _, .driveGenerator g input => drive δ frames run fuel s h g input
  | _, .resumeAsync i response =>
    match found : h.suspensions i with
    | none => .error "missing async suspension"
    | some a => do
      let b ← start δ frames run fuel s
        {h with suspensions := fun j => if j = i then none else h.suspensions j}
        a.context a.capability (a.resume response)
      return ⟨_,_,b.next,.resumeAsync found b.proof⟩
  | _, cmd => command δ run s h cmd

end Segment
end Ecma262.Runtime.Runner
