module

public import Ecma262.Runtime.Runner.Waiters.Service

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Waiters.Timers

def host (a : Nat) (canSuspend : Bool := true) : Host :=
  {isolatedHost a canSuspend with importAttributes := ⟨[lit "type"]⟩}

inductive Input where
  | js (source : SourceText)
  | json (source : JSString)

def Input.parse (r : Realm) : Input → Program (ParseResult ModuleId)
  | .js source => parseSourceModule r source
  | .json source => reportSyntaxErrors r (parseJSONModule r source)

/-- The second component is true exactly for a JSON request. Requests
with any other attribute list are left for a different host. -/
abbrev Address := JSString × Bool

/-- An in-memory, case-sensitive directory. The optional complete list
of names lets the host distinguish missing files from present files
whose source it did not offer, including unsupported module kinds. -/
structure Directory where
  sources : List (JSString × SourceText) := []
  json : List (JSString × JSString) := []
  names : Option (List JSString) := none

def Directory.input (files : Directory) (key : Address) : Option Input :=
  if key.2 then (files.json.lookup key.1).map Input.json
  else (files.sources.lookup key.1).map Input.js

def sibling (s : JSString) : Bool :=
  match s.val.map Fin.val with
  | 46 :: 47 :: name =>
    (name.reverse.take 3 == [115,106,46] || name.reverse.take 5 == [110,111,115,106,46]) &&
      name.all (fun n => (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) ||
        (97 ≤ n && n ≤ 122) || [45,46,95].contains n)
  | _ => false

/-- This in-memory host has no package registry. Names that contain no
path separator or URL scheme separator are bare names, even if they
contain spaces or non-ASCII code units. An explicit source always wins. -/
def bare (s : JSString) : Bool :=
  !s.val.isEmpty && s.val.all fun u => u.val != 47 && u.val != 92 && u.val != 58

/-- The empty specifier is absent in this directory host. This is a
host resolution decision after evaluating the import expression. -/
def Directory.absent (files : Directory) (key : Address) : Bool :=
  key.1.val.isEmpty || bare key.1 || (sibling key.1 && files.names.any (fun names => !names.contains key.1))

abbrev Cache := List (Address × ModuleId)

inductive Target where
  | graph | dynamic

structure Request where
  target : Target
  name : Address
  source : Option Input

def pick (files : Directory) (h : Heap) : Option Request := do
  let (target,req) ← match h.loadRequests, h.dynamicRequests with
    | g :: _, _ => some (Target.graph,g.request)
    | [], d :: _ => some (Target.dynamic,d.request)
    | [], [] => none
  let json := req.attributes == [Grammar.ImportAttribute.mk (lit "type") (lit "json")]
  guard (req.attributes.isEmpty || json)
  let name := (req.specifier,json)
  let source := files.input name
  guard (source.isSome || files.absent name)
  return ⟨target,name,source⟩

def finish (r : Realm) (target : Target) (result : ModuleCompletion) : Program Unit :=
  match target with
  | .graph => finishLoadingImportedModule r 0 result
  | .dynamic => finishDynamicImport r 0 result

/-- The cache is shared between the two kinds of payload, so an import
back into a currently loading module has the same identity. -/
def resolve (r : Realm) (cache : Cache) (req : Request) : Program Cache := do
  match cache.lookup req.name with
  | some id =>
    finish r req.target (.ok id)
    return cache
  | none =>
    let some source := req.source | do
      let reason ← thrownValue r (.fault .typeError)
      finish r req.target (.error reason)
      return cache
    match ← Input.parse r source with
    | .error errors =>
      finish r req.target (.error (.object errors.first))
      return cache
    | .ok id =>
      finish r req.target (.ok id)
      return (req.name,id) :: cache

/-- Drain reactions and timers before a deferred completion. A
completion can issue new graph requests and enqueue further jobs. -/
inductive Steps (δ : Dispatch) (r : Realm) (files : Directory) :
    Cache → Heap → Heap → Cache → Nat → Prop where
  | done (jobs : Service δ r h f) (stop : pick files f = none) :
      Steps δ r files cache h f cache 0
  | next (jobs : Service δ r h mid) (queued : pick files mid = some req)
      (loaded : Runs δ mid (resolve r cache req) after (.ok updated))
      (rest : Steps δ r files updated after f resultCache n) :
      Steps δ r files cache h f resultCache (n+1)

def Schedule (δ : Dispatch) (r : Realm) (files : Directory) (cache : Cache)
    (h f : Heap) (last : Cache) := ∃ n, Steps δ r files cache h f last n

/-- The balance includes outstanding requests, even when the host
cannot resolve a name. The count comes from actual resolution steps. -/
def Balanced (h : Heap) (n : Nat) : Prop :=
  h.issuedGraph.length + h.issuedDynamic.length =
    h.loadRequests.length + h.dynamicRequests.length + n

structure Certificate (p : Prop) : Type 1 where
  checked : p

def auditCounts (h : Heap) (n : Nat) : Except String (Certificate (Balanced h n)) :=
  if valid : h.issuedGraph.length + h.issuedDynamic.length =
      h.loadRequests.length + h.dynamicRequests.length + n then .ok ⟨valid⟩
  else .error "deferred import completions disagree with issued requests"

def taken (h : Heap) : Nat :=
  h.issuedGraph.length + h.issuedDynamic.length -
    (h.loadRequests.length + h.dynamicRequests.length)

theorem Balanced.count (ok : Balanced h n) : taken h = n := by
  unfold taken
  rw [ok,Nat.add_sub_cancel_left]

def Audited (δ : Dispatch) (r : Realm) (files : Directory) (cache : Cache)
    (h f : Heap) (last : Cache) (previous : Nat) (observed : Heap) :=
  ∃ n, Steps δ r files cache h f last n ∧ Balanced observed (previous+n)

theorem Audited.schedule (a : Audited δ r files cache h f last previous observed) :
    Schedule δ r files cache h f last := by
  obtain ⟨_,steps,_⟩ := a
  exact ⟨_,steps⟩

theorem Schedule.ends (path : Schedule δ r files cache h f resultCache) :
    f.contexts = [] ∧ f.promiseJobs = [] ∧ f.waitTimeouts = [] ∧ pick files f = none := by
  obtain ⟨_,steps⟩ := path
  induction steps with
  | done jobs stop => exact ⟨jobs.ends.1,jobs.ends.2.1,jobs.ends.2.2,stop⟩
  | next _ _ _ _ ih => exact ih

theorem Schedule.trace (iso : δ.host.isolatedWaiters = true)
    (path : Schedule δ r files cache h f resultCache) : Waiters.Trace.Between δ h f := by
  obtain ⟨_,steps⟩ := path
  induction steps with
  | done jobs _ => exact jobs.trace iso
  | next jobs _ loaded _ ih =>
    exact fun prior => ih (Waiters.Trace.runtime iso loaded (jobs.trace iso prior))

structure Batch (δ : Dispatch) (r : Realm) (files : Directory) (cache : Cache) (h : Heap) where
  heap : Heap
  next : Supply
  resultCache : Cache
  count : Nat
  proof : Steps δ r files cache h heap resultCache count

def Batch.audit (b : Batch δ r files cache h) (previous : Nat) (observed : Heap) :
    Except String (Certificate (Audited δ r files cache h b.heap b.resultCache previous observed)) :=
  do
    let ⟨valid⟩ ← auditCounts observed (previous + b.count)
    return ⟨⟨_,b.proof,valid⟩⟩

def service (fs : Frames δ) (r : Realm) (files : Directory) (fuel jobLimit timerLimit : Nat) :
    Nat → (cache : Cache) → Supply → (h : Heap) → Except String (Batch δ r files cache h)
  | count,cache,next,h => do
    let batch ← Waiters.Timers.service fs r fuel jobLimit timerLimit next h
    match found : pick files batch.heap with
    | none => return ⟨_,batch.next,cache,0,.done batch.proof found⟩
    | some req =>
      match count with
      | 0 => throw "module loading search exhausted"
      | n+1 =>
        let ⟨after,.ok updated,s,loaded⟩ ← evaluateWith δ fs fuel batch.next batch.heap
          (resolve r cache req) | throw "deferred module completion was abrupt"
        let tail ← service fs r files fuel jobLimit timerLimit n updated s after
        return ⟨_,tail.next,tail.resultCache,tail.count+1,.next batch.proof found loaded tail.proof⟩

end Ecma262.Runtime.Runner.Deferred
