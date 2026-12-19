module

public import Ecma262.Runtime.Runner.Write
public import Ecma262.Runtime.Runner.Propose
public import Ecma262.Runtime.Runner.Enumeration
public import Ecma262.Grammar.Chart.Native
public import Ecma262.Runtime.Runner.Resolution
public import Ecma262.Runtime.Runner.ParseIndex
public import Ecma262.NumberRendering.Choose
public import Ecma262.Runtime.Core
public import Ecma262.Runtime.Runner.Waiters.Command
public import Ecma262.RegExp.Reader.Escape.Periodic.Display

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- Allocation hints are external to the runtime and checked at use.
Failure of a search is not a JavaScript completion. -/
structure Supply where
  earliestUTC : Date.Time := ⟨0,by decide⟩
  utcStep : Nat := 0
  /-- Spacing between fresh candidates can reserve room for named realm slots.
  Every object and environment allocation still checks actual freshness. -/
  gap : Nat := 0
  object : Nat := 1000
  environment : Nat := 1000
  sharedBlock : Nat := 0
  symbol : Nat := 1000
  script : Nat := 0
  record : Nat := 0
  moduleId : Nat := 0
  loading : Nat := 0
  graphBudget : Nat := 20000
  parses : List Entry := []
  parseIndex : ParseIndex parses := ParseIndex.build parses
  patternBudget : Nat := 200000
  reader : ParseReader := fun _ _ _ _ => .error "parser witness needed"

/-- Optional simulation policy. Each read advances from the most recent
clock value without slipping below the host timer floor. The default
retains the existing clock choices. Explicit clock streams take priority. -/
def Supply.clockFloor (s : Supply) (h : Heap) : Date.Time :=
  if s.utcStep = 0 then s.earliestUTC else
    ⟨max s.earliestUTC.val (min 8640000000000000 (h.lastUTC.val + s.utcStep)),
      by have := s.earliestUTC.property; omega⟩

theorem Supply.sampleTime (s : Supply) (h : Heap) :
    (Memory.Waiters.Instant.later h.lastUTC (s.clockFloor h)).val =
      max s.earliestUTC.val (min 8640000000000000 (h.lastUTC.val + s.utcStep)) := by
  have := h.lastUTC.property
  rw [Memory.Waiters.Instant.later_val,clockFloor]
  split
  · omega
  · simp only
    omega

structure Answer (relation : Heap → Outcome α → Prop) where
  heap : Heap
  result : Outcome α
  next : Supply
  proof : relation heap result

abbrev Search (relation : Heap → Outcome α → Prop) := Except String (Answer relation)
abbrev Evaluate (δ : Dispatch) :=
  {α : Type} → Supply → (h : Heap) → (p : Program α) → Search (Runs δ h p)

def empty : Heap := {objects := fun _ => none, envs := fun _ => none}

def hook {δ : Dispatch} (run : Evaluate δ) (s : Supply) (h : Heap)
    (cmd : Command α) (body : Program α)
    (lift : ∀ {h' x}, Runs δ h body h' (.ok x) → Executes δ h cmd h' (.ok x)) :
    Search (Executes δ h cmd) := do
  let ⟨_after,result,next,proof⟩ ← run s h body
  match result, proof with
  | .ok _, ok => return ⟨_,_,next,lift ok⟩
  | .error _, _ => throw "host hook requires normal completion"

def command (δ : Dispatch) (run : Evaluate δ) (s : Supply) (h : Heap) :
    {α : Type} → (cmd : Command α) → Search (Executes δ h cmd)
  | _, .resolve (some x) => .ok ⟨h,.ok x,s,.resolve⟩
  | _, .resolve none => .error "no witness for a required value"
  | _, .read o =>
    match found : h.objects o with
    | some c => .ok ⟨h,.ok c,s,.read found⟩
    | none => .error s!"missing object {o.id}"
  | _, .write o c =>
    match found : h.objects o with
    | some _ => .ok ⟨h.set o c,.ok (),s,.write found⟩
    | none => .error s!"missing object {o.id} at write"
  | _, .newObject _ =>
    match free : h.objects ⟨s.object⟩ with
    | none => .ok ⟨_,_,{s with object := s.object+1+s.gap},.alloc free⟩
    | some _ => .error s!"occupied allocation candidate {s.object}"
  | _, .newIntrinsic o _ =>
    match free : h.objects o with
    | none => .ok ⟨_,_,s,.intrinsic free⟩
    | some _ => .error s!"duplicate intrinsic {o.id}"
  | _, .registerRealm r =>
    match free : h.realms r.identity with
    | some _ => .error "realm already registered"
    | none =>
      if owner : r.agentSignifier = δ.host.agentSignifier then
        .ok ⟨_,_,s,.registerRealm free owner⟩
      else .error "agent signifier mismatch"
  | _, .wellKnown e =>
    if mem : e ∈ h.wellKnown then .ok ⟨_,_,s,.wellKnownShared mem⟩
    else if fresh : h.symbolAllocated e.symbol = false ∧ h.symbolDescriptions e.symbol = none then
      if distinct : ∀ x ∈ h.wellKnown, x.key ≠ e.key then
        .ok ⟨_,_,s,.wellKnownNew fresh distinct⟩
      else .error "well-known symbol rebound"
    else .error s!"well-known symbol {e.symbol.id} already allocated"
  | _, .description _ => .ok ⟨_,_,s,.description⟩
  | _, .registry => .ok ⟨_,_,s,.registry⟩
  | _, .register key =>
    let name : SymbolId := ⟨s.symbol⟩
    if fresh : h.symbolAllocated name = false ∧ h.symbolDescriptions name = none then
      if absent : h.registry.find? (fun e => e.key == key) = none then
        .ok ⟨_,_,{s with symbol := s.symbol+1},.register (s := name) fresh absent⟩
      else .error "symbol registry key already present"
    else .error s!"occupied symbol candidate {s.symbol}"
  | _, .newSymbol _ =>
    let name : SymbolId := ⟨s.symbol⟩
    if fresh : h.symbolAllocated name = false ∧ h.symbolDescriptions name = none then
      .ok ⟨_,_,{s with symbol := s.symbol+1},.newSymbol (s := name) fresh⟩
    else .error s!"occupied symbol candidate {s.symbol}"
  | _, .string us =>
    if size : us.length < 2^53 then .ok ⟨_,_,s,.string size⟩
    else .error "string exceeds the language limit"
  | _, .contexts => .ok ⟨_,_,s,.contexts⟩
  | _, .replaceTop _ => .ok ⟨_,_,s,.replaceTop⟩
  | _, .replaceContexts _ => .ok ⟨_,_,s,.replaceContexts⟩
  | _, .newGlobalEnv i _ =>
    match free : h.envs i with
    | none => .ok ⟨_,_,s,.newGlobalEnv free⟩
    | some _ => .error "global environment already allocated"
  | _, .newEnv _ =>
    match free : h.envs ⟨s.environment⟩ with
    | none => .ok ⟨_,_,{s with environment := s.environment+1+s.gap},.newEnv free⟩
    | some _ => .error s!"occupied environment candidate {s.environment}"
  | _, .readEnv i =>
    match live : h.envs i with
    | some _ => .ok ⟨_,_,s,.readEnv live⟩
    | none => .error s!"missing environment {i.id}"
  | _, .writeEnv i _ =>
    match live : h.envs i with
    | some _ => .ok ⟨_,_,s,.writeEnv live⟩
    | none => .error s!"missing environment {i.id} at write"
  | _, .invoke o m =>
    match found : h.objects o with
    | none => .error s!"missing receiver {o.id}"
    | some c =>
      match body : δ.body h.contexts o c m with
      | none => .error s!"no method on {o.id}"
      | some p => do
        let a ← run s h p
        return ⟨a.heap,a.result,a.next,.invoke found body a.proof⟩
  | _, .agent => .ok ⟨_,_,s,.agent⟩
  | _, .canAllocate .. => .ok ⟨_,_,s,.canAllocate⟩
  | _, .outsideFragment _ => .error "unsupported source construct"
  | _, .startEnumeration iterator target =>
    match free : h.enumerations iterator with
    | some _ => .error "iterator already has an enumeration guard"
    | none =>
      match guardAt (fun i => (h.objects i).map Cell.enumerationView) target s.graphBudget with
      | none => .error "no certified for-in prototype chain"
      | some guard => .ok ⟨_,_,s,.startEnumeration free guard.property⟩
  | _, .enumerationChoice iterator =>
    match found : h.enumerations iterator with
    | none => .error "missing enumeration guard"
    | some _ => .ok ⟨_,_,s,.enumerationChoice (policy := none) found⟩
  | _, .resizeBuffer o n => do
    let ⟨h',out,next,proof⟩ ← run s h (δ.host.resizeBuffer o n)
    if same : h'.detachments o = h.detachments o then
      match found : BufferHook.slots h' o with
      | none => throw "buffer lost its internal slots during resize"
      | some slots =>
        if attached : slots.detached = false then
          match out,proof with
          | .ok true,yes =>
            if size : slots.byteLength = n then
              return ⟨_,_,next,.resizeBuffer yes ⟨trivial,same,slots,found,attached,fun _ => size⟩⟩
            else throw "host reported an incorrect length after resize"
          | .ok false,no =>
            return ⟨_,_,next,.resizeBuffer no ⟨trivial,same,slots,found,attached,by simp⟩⟩
          | .error (.returned _),_ => throw "invalid resize completion"
          | .error (.thrown _),abrupt | .error (.fault _),abrupt =>
            return ⟨_,_,next,.resizeBuffer abrupt ⟨trivial,same,slots,found,attached,by simp⟩⟩
        else throw "host detached the buffer during resize"
    else throw "host changed the buffer detachment count"
  | _, .growBuffer o n => do
    let ⟨_,out,next,proof⟩ ← run s h (δ.host.growBuffer o n)
    match out,proof with
    | .ok false,ok => return ⟨_,_,next,.growBuffer ok .fallback⟩
    | .error (.fault .rangeError),err => return ⟨_,_,next,.growBuffer err .rangeError⟩
    | _,_ => throw "host growth needs a checked memory observation"
  | _, .nativeText fn name =>
    match Grammar.Chart.nativeText name s.patternBudget with
    | none => .error "no certified native function source"
    | some text =>
      match chosen : h.nativeTexts fn with
      | none => .ok ⟨_,_,s,.nativeText text.property (by simp [chosen])⟩
      | some old =>
        if same : old = text.val then .ok ⟨_,_,s,.nativeText text.property (by
          intro prior p
          rw [chosen] at p
          exact (Option.some.inj p).symm.trans same)⟩
        else .error "previous native function spelling differs"
  | _, .newModule _ =>
    match fresh : h.modules ⟨s.moduleId⟩ with
    | some _ => .error "module address already occupied"
    | none => .ok ⟨_,_,{s with moduleId := s.moduleId+1},.newModule fresh⟩
  | _, .readModule m =>
    match found : h.modules m with
    | none => .error s!"missing module {m.id}"
    | some _ => .ok ⟨_,_,s,.readModule found⟩
  | _, .writeModule m _ =>
    match found : h.modules m with
    | none => .error s!"missing module {m.id} at write"
    | some _ => .ok ⟨_,_,s,.writeModule found⟩
  | _, .incrementModuleOrder => .ok ⟨_,_,s,.incrementModuleOrder⟩
  | _, .resolveExport m name =>
    match resolve h.moduleGraph m name s.graphBudget with
    | none => .error s!"unverified export resolution in module {m.id}"
    | some result => .ok ⟨_,_,s,.resolveExport result.property⟩
  | _, .exportedNames m =>
    match exported h.moduleGraph m s.graphBudget with
    | none => .error s!"unverified export list in module {m.id}"
    | some result => .ok ⟨_,_,s,.exportedNames result.property⟩
  | _, .moduleNamespace m =>
    match found : h.modules m with
    | none => .error s!"missing namespace owner {m.id}"
    | some x =>
      if ready : x.cyclic = true → x.status ≠ .new ∧ x.status ≠ .unlinked then
        .ok ⟨_,_,s,.moduleNamespace found ready⟩
      else .error "premature module namespace request"
  | _, .cacheNamespace m _ =>
    match found : h.modules m with
    | none => .error s!"missing namespace owner {m.id}"
    | some x =>
      if fresh : x.namespaceObject = none then .ok ⟨_,_,s,.cacheNamespace found fresh⟩
      else .error "existing module namespace"
  | _, .newLoadingState _ =>
    match fresh : h.loadingStates s.loading with
    | some _ => .error "occupied loading state"
    | none => .ok ⟨_,_,{s with loading := s.loading+1},.newLoadingState fresh⟩
  | _, .readLoadingState i =>
    match found : h.loadingStates i with
    | none => .error "missing loading state"
    | some _ => .ok ⟨_,_,s,.readLoadingState found⟩
  | _, .writeLoadingState i _ =>
    match found : h.loadingStates i with
    | none => .error "missing loading state at write"
    | some _ => .ok ⟨_,_,s,.writeLoadingState found⟩
  | _, .requestModule _ => .ok ⟨_,_,s,.requestModule⟩
  | _, .takeRequest i =>
    match found : h.loadRequests[i]? with
    | none => .error "no pending module request at this index"
    | some _ => .ok ⟨_,_,s,.takeRequest found⟩
  | _, .requestDynamic _ => .ok ⟨_,_,s,.requestDynamic⟩
  | _, .takeDynamicRequest i =>
    match found : h.dynamicRequests[i]? with
    | none => .error "no pending dynamic import at this index"
    | some _ => .ok ⟨_,_,s,.takeDynamicRequest found⟩
  | _, .hostLoadImportedModule ref req data =>
    hook run s h _ (δ.host.loadImportedModule ref req data) (fun p => .hostLoadImportedModule p)
  | _, .getImportMetaProperties m =>
    hook run s h _ (δ.host.getImportMetaProperties m) (fun p => .getImportMetaProperties p)
  | _, .finalizeImportMeta obj m => do
    let a ← run s h (δ.host.finalizeImportMeta obj m)
    match a with
    | ⟨_,.error _,_,_⟩ => throw "abrupt import.meta finalization"
    | ⟨_,.ok (),next,p⟩ => return ⟨_,_,next,.finalizeImportMeta p⟩
  | _, .supportedAttributes => .ok ⟨_,_,s,.supportedAttributes⟩
  | _, .syntheticSteps id m =>
    match found : δ.host.syntheticSteps id m with
    | none => .error "missing synthetic module evaluation steps"
    | some action => do
      let a ← run s h action
      return ⟨_,_,a.next,.syntheticSteps found a.proof⟩
  | _, .moduleEnv _ => .ok ⟨_,_,s,.moduleEnv⟩
  | _, .newScript _ =>
    match free : h.scripts s.script with
    | none => .ok ⟨_,_,{s with script := s.script+1},.newScript free⟩
    | some _ => .error "script already allocated"
  | _, .readScript id =>
    match present : h.scripts id with
    | some _ => .ok ⟨_,_,s,.readScript present⟩
    | none => .error "missing script"
  | _, .readImportHistory _ => .ok ⟨_,_,s,.readImportHistory⟩
  | _, .writeImportHistory .. => .ok ⟨_,_,s,.writeImportHistory⟩
  | _, .readArray o =>
    match present : h.objects o with
    | none => .error "missing array"
    | some c =>
      match prop : c.base.own lengthKey with
      | some ⟨.data (.number n) w,false,false⟩ =>
        let i := n.intForBits.toNat
        if h : i < 2^32 ∧ n = Number.ofInt i then
          .ok ⟨_,_,s,.readArray present (n := i) (w := w) ⟨h.1,by rw [← h.2]; exact prop⟩⟩
        else .error "invalid array length"
      | _ => .error "missing array length data property"
  | _, .bigText z b =>
    if size : (BigInt.render z b).length < 2^53 then
      .ok ⟨_,_,s,.bigText (s := ⟨_,size⟩) rfl⟩
    else .error "BigInt spelling exceeds the string length limit"
  | _, .format n b =>
    let value := Number.chooseString n b
    .ok ⟨_,_,s,.format value.property⟩
  | _, .shortestDecimal m =>
    if nz : m ≠ 0 then
      let w := Number.Numeral.chooseShortest decimal m nz
      .ok ⟨_,_,s,.shortestDecimal w.property.1 w.property.2⟩
    else .error "shortest significand requires nonzero magnitude"
  | _, .escapePattern slots =>
    match found : RegExp.Reader.display slots s.patternBudget
        (h.escapedPatterns slots.source slots.flags) with
    | none => .error "no certified pattern spelling"
    | some answer => .ok ⟨_,_,s,.escapePattern answer.property (by
        intro prior chosen
        rw [chosen] at found
        exact (RegExp.Reader.display_stable slots s.patternBudget prior
          (s := answer.val) (by rw [found]; rfl)).symm)⟩
  | _, .literalValid annexB literal =>
    match RegExp.Reader.totalLiteralValid annexB literal s.patternBudget with
    | .error e => .error s!"regular expression literal search failed — {repr e}"
    | .ok (.inl ok) => .ok ⟨_,_,s,.validLiteral ok.down⟩
    | .ok (.inr bad) => .ok ⟨_,_,s,.invalidLiteral bad.down⟩
  | _, .parsePattern annexB text flags =>
    let parsed := RegExp.Reader.totalParsePattern annexB text flags s.patternBudget
    .ok ⟨_,_,s,.parsePattern parsed.property⟩
  | _, .matchPattern slots text i =>
    match RegExp.Executable.run slots text i with
    | none => .error "no certified pattern execution"
    | some result => .ok ⟨_,_,s,.matchPattern result.property⟩
  | _, .parse cfg goal args source =>
    match s.parseIndex.find cfg goal args source with
    | some (.parsed _ accepted) => .ok ⟨_,_,s,.parse accepted⟩
    | some (.rejected bad) => .ok ⟨_,_,s,rejection_iff.mpr bad⟩
    | none =>
      match s.reader cfg goal args source with
      | .error msg => .error msg
      | .ok verdict =>
        let e : Entry := ⟨cfg,goal,args,source,verdict⟩
        let next := {s with parses := e :: s.parses, parseIndex := s.parseIndex.push e}
        match verdict with
        | .parsed _ accepted => .ok ⟨_,_,next,.parse accepted⟩
        | .rejected bad => .ok ⟨_,_,next,rejection_iff.mpr bad⟩
  | _, .directEval r v strict =>
    match found : δ.eval r v strict with
    | some body => do
      let a ← run s h body
      return ⟨_,_,a.next,.directEval found a.proof⟩
    | none => .error "direct eval unavailable"
  | _, .hostEnsure o => do
    let a ← run s h (δ.host.ensure o)
    if valid : Host.normalOrThrow a.result then
      if ok : a.result.isOk = δ.host.allows o then return ⟨_,_,a.next,.hostEnsure a.proof ok valid⟩
      else throw "inconsistent host policy"
    else throw "invalid completion from HostEnsureCanAddPrivateElement"
  | _, .ensureCompile req => do
    let a ← run s h (δ.host.ensureCompile req)
    if valid : Host.normalOrThrow a.result then return ⟨_,_,a.next,.ensureCompile a.proof valid⟩
    else throw "invalid completion from HostEnsureCanCompileStrings"
  | _, .debugAction => hook run s h _ δ.host.debugAction (fun p => .debugAction p)
  | _, .codeForEval _ => .ok ⟨_,_,s,.codeForEval⟩
  | _, .sourceAvailable _ => .ok ⟨_,_,s,.sourceAvailable⟩
  | _, .agentSignifier => .ok ⟨_,_,s,.agentSignifier⟩
  | _, .agentCanSuspend => .ok ⟨_,_,s,.agentCanSuspend⟩
  | _, .newPrivateName _ => .ok ⟨_,_,s,.newPrivateName⟩
  | _, .claimGeneratorAwait _ => .ok ⟨_,_,s,.claimGeneratorAwait⟩
  | _, .reserveSuspension => .ok ⟨_,_,s,.reserveSuspension⟩
  | _, .generatorKind => .ok ⟨_,_,s,.generatorKind⟩
  | _, .discardGenerator _ => .ok ⟨_,_,s,.discardGenerator⟩
  | _, .newTemplateRoot => .ok ⟨_,_,s,.newTemplateRoot⟩
  | _, .templateObject .. => .ok ⟨_,_,s,.templateObject⟩
  | _, .cacheTemplate r site _ =>
    match free : h.templates r.identity site with
    | none => .ok ⟨_,_,s,.cacheTemplate free⟩
    | some _ => .error "existing template"
  | _, .newRecord _ =>
    match free : h.promiseRecords ⟨s.record⟩ with
    | none => .ok ⟨_,_,{s with record := s.record+1},.newRecord free⟩
    | some _ => .error "existing promise record"
  | _, .readRecord i =>
    match live : h.promiseRecords i with
    | some _ => .ok ⟨_,_,s,.readRecord live⟩
    | none => .error "missing promise record"
  | _, .writeRecord i _ =>
    match live : h.promiseRecords i with
    | some _ => .ok ⟨_,_,s,.writeRecord live⟩
    | none => .error "missing promise record at write"
  | _, .makeJobCallback fn => hook run s h _ (δ.host.makeJobCallback fn) (fun p => .makeJobCallback p)
  | _, .enterJobCallback cb recv args =>
    hook run s h _ (δ.host.enterJobCallback cb recv args) (fun p => .enterJobCallback p)
  | _, .leaveJobCallback cb recv args saved out =>
    hook run s h _ (δ.host.leaveJobCallback cb recv args saved out) (fun p => .leaveJobCallback p)
  | _, .enqueuePromise .. => .ok ⟨_,_,s,.enqueuePromise⟩
  | _, .trackRejection .. => .ok ⟨_,_,s,.trackRejection⟩
  | _, .derefTarget _ => .ok ⟨_,_,s,.derefTarget⟩
  | _, .keepAlive _ => .ok ⟨_,_,s,.keepAlive⟩
  | _, .clearKept => .ok ⟨_,_,s,.clearKept⟩
  | _, .chooseCleared _ => .ok ⟨_,_,s,.stopCleanup⟩
  | _, .cleanupError _ => .ok ⟨_,_,s,.cleanupError⟩
  | _, .pause => .ok ⟨_,_,s,.pause⟩
  | _, .waitPadding => .ok ⟨_,_,s,.waitPadding⟩
  | _, .sortNext .. =>
    match policy : δ.sortPolicy with
    | some _ => .ok ⟨_,_,s,.sortNext policy⟩
    | none => .error "sort policy needed"
  | _, .now => do
    let done ← Waiters.sample δ h (s.clockFloor h)
    return ⟨_,_,s,done.proof⟩
  | _, .random _ =>
    match source : δ.host.random with
    | some _ => .ok ⟨_,_,s,.random source⟩
    | none => .error "no host random stream"
  | _, .yieldValue _ => .error "yield requires a generator context"
  | _, .suspendAt _ => .error "await requires a suspension context"
  | _, .driveGenerator .. | _, .resumeAsync .. => .error "resumption requires the suspension evaluator"
  | _, .waiter op => do
    let done ← Waiters.command δ h op
    return ⟨_,_,s,done.proof⟩
  | _, .resumeWait k w => do
    let done ← Waiters.resume δ h k w
    return ⟨_,_,s,done.proof⟩
  | _, .enqueueWaitTimeout r k w delay => do
    let done ← Waiters.enqueue δ h r k w delay
    return ⟨_,_,s,done.proof⟩
  -- These are operational candidates. A complete source run must pass
  -- the memory checker on the resulting log before reporting it.
  | _, .newSharedBlock _ =>
    match fresh : h.sharedBlocks s.sharedBlock with
    | some _ => .error "shared block allocation candidate already in use"
    | none => .ok ⟨_,_,{s with sharedBlock := s.sharedBlock+1},.newSharedBlock fresh⟩
  | _, .recordWrite r _ _ bs =>
    if ok : bs.length = r.size then .ok ⟨_,_,s,.recordWrite ok⟩
    else .error "shared write has the wrong width"
  | _, .recordRead r _ _ => do
    let some bs := Propose.read h.memoryEvents r | throw "shared read lacks a prior write"
    if ok : bs.length = r.size then return ⟨_,_,s,.recordRead ok⟩
    else throw "shared read has the wrong width"
  | _, .compareExchange r expect replace => do
    let some bs := Propose.read h.memoryEvents r | throw "compare-exchange lacks a prior write"
    if ok : bs.length = r.size ∧ expect.length = r.size ∧ replace.length = r.size then
      return ⟨_,_,s,.compareExchange ok.1 ok.2.1 ok.2.2⟩
    else throw "compare-exchange has the wrong width"
  | _, .recordRMW r payload _ => do
    let some bs := Propose.read h.memoryEvents r | throw "read-modify-write lacks a prior write"
    if ok : bs.length = r.size ∧ payload.length = r.size then
      return ⟨_,_,s,.recordRMW ok.1 ok.2⟩
    else throw "read-modify-write has the wrong width"

def iterations (δ : Dispatch) (run : Evaluate δ) (body : σ → Program (σ ⊕ β)) :
    Nat → Supply → (h : Heap) → (state : σ) → Search (Repeats δ h state body)
  | 0, _, _, _ => .error "iteration search exhausted"
  | fuel+1, s, h, state => do
    let ⟨mid,response,next,step⟩ ← run s h (body state)
    match response, step with
    | .error _, proof => return ⟨_,_,next,.abrupt proof⟩
    | .ok (.inr _), proof => return ⟨_,_,next,.stop proof⟩
    | .ok (.inl more), proof =>
      let a ← iterations δ run body fuel next mid more
      return ⟨a.heap,a.result,a.next,.more proof a.proof⟩

end Ecma262.Runtime.Runner
