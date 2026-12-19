module

public import Ecma262.Runtime.EnumerationPolicy
public import Ecma262.Runtime.EnumerationAudit.Engine

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- These four exemptions are exhaustive. Mapped arguments are not
exempt. Their parameter map can change values, but attributes and
deletions of mapped properties go through the ordinary property store.
Virtual String indices are immutable. -/
abbrev view := Cell.enumerationView

/-- Declarative, side-effect-free initialization. The chain proof stops
before the first exempt object's prototype would have to be consulted. -/
def initialGuard (h : Heap) (target : ObjectId) : Guard → Prop :=
  Initial (fun o => (h.objects o).map view) target

def cursor (o : ObjectId) (state : ForInIterator) : Cursor :=
  ⟨o,state.visited,state.remaining⟩

def schedule (policy : Policy) (o : ObjectId) (state : ForInIterator)
    (keys : List Key) : ForInIterator :=
  let c := cursor o state
  let pending :=
    if state.objectVisited then policy.resume c (stringKeysOnly keys)
    else (policy.order c (state.remaining ++ stringKeysOnly keys)).names
  {state with objectVisited := true,remaining := pending}

/-- A new level must use all of the string keys returned by OwnPropertyKeys. -/
theorem schedule_new (policy : Policy) (o : ObjectId) (state : ForInIterator)
    (fresh : state.objectVisited = false) (keys : List Key) :
    (schedule policy o state keys).remaining.Perm (state.remaining ++ stringKeysOnly keys) := by
  simp only [schedule,fresh,Bool.false_eq_true,↓reduceIte]
  exact Reordering.permutation _

theorem string_keys (xs : List Key) (k : JSString) :
    k ∈ stringKeysOnly xs ↔ Key.str k ∈ xs := by
  induction xs with
  | nil => simp [stringKeysOnly]
  | cons x xs ih =>
    unfold stringKeysOnly at *
    cases x <;> simp [ih]

/-- Refreshing a suspended level cannot drop an unprocessed key.
Every newly scheduled key needs a real string entry in the fresh
snapshot and must not already be shadowed. -/
theorem schedule_resume (policy : Policy) (o : ObjectId) (state : ForInIterator)
    (old : state.objectVisited = true) (keys : List Key) (k : JSString) :
    k ∈ (schedule policy o state keys).remaining ↔
      k ∈ state.remaining ∨ (Key.str k ∈ keys ∧ k ∉ state.visited ∧
        k ∉ state.remaining ∧ policy.includeNew (cursor o state) k = true) := by
  simp only [schedule,old,↓reduceIte,Policy.resume_iff,string_keys,cursor]

/-- The alternate engine uses the private iterator's real remaining and
visited slots. On entry to next, an already visited level may refresh
its snapshot. Subsequent holes are skipped without repeatedly refreshing
or restarting the level. Empty snapshots still consult GetPrototypeOf. -/
def scheduledStep (r : Realm) (id : ObjectId) (policy : Policy)
    (entering : Bool) : Program (Bool ⊕ Value) := do
  let state ← required (← read id).forInIterator
  let some obj := state.object | required none
  if !state.objectVisited || entering then
    let keys ← if !state.objectVisited || policy.refresh (cursor obj state)
      then invoke obj .ownKeys else pure []
    writeForIn id (schedule policy obj state keys)
    return .inl false
  if let name :: rest := state.remaining then
    let popped := {state with remaining := rest}
    writeForIn id popped
    unless state.visited.contains name do
      if let some desc ← invoke obj (.own (.str name)) then
        writeForIn id {popped with visited := state.visited ++ [name]}
        if desc.enumerable then
          return .inr (.object (← createIterResultObject r (.string name) false))
    return .inl false
  let proto ← invoke obj .getProto
  writeForIn id {state with object := proto,objectVisited := false}
  if proto.isNone then return .inr (.object (← createIterResultObject r .undefined true))
  return .inl false

def next (r : Realm) (recv : Value) : Option Policy → Program Value
  | none => forInNext r recv
  | some policy =>
    match policy.plan with
    | some plan => bufferedNext r recv plan
    | none => do
      let .object id := recv | required none
      Program.repeatFrom true (scheduledStep r id policy)

/-- The host may elect to keep the reference algorithm after a trigger.
Before any trigger it has no power to change even the order of traps. -/
def select (guard : Guard) (policy : Option Policy) : Option Policy :=
  match guard with
  | .varying => policy
  | .watch .. => none

/-- The runtime can only use a replacement order when the chain was
exempt initially or an actual heap transition released its ordering constraint. -/
def dispatch (r : Realm) (recv : Value) : Program Value := do
  let .object id := recv | required none
  let (guard,choice) ← Program.issue (.enumerationChoice id)
  next r recv (select guard choice)

def Allowed (r : Realm) (δ : Dispatch) (guard : Guard) (id : ObjectId)
    (h h' : Heap) (out : Outcome Value) : Prop :=
  ∃ policy, Runs δ h (next r (.object id) (select guard policy)) h' out

private def ChoiceEvidence (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .enumerationChoice i, result =>
    ∃ g p, h.enumerations i = some g ∧ h' = h ∧ result = .ok (g,p)
  | _, _, _ => True

private theorem choice_evidence {h h' : Heap} {cmd : Command α}
    (step : Executes δ h cmd h' result) : ChoiceEvidence h h' cmd result := by
  cases step <;> try exact True.intro
  case enumerationChoice found => exact ⟨_,_,found,rfl,rfl⟩

theorem dispatch_iff (r : Realm) (δ : Dispatch) (guard : Guard) (id : ObjectId)
    (h h' : Heap) (out : Outcome Value) (found : h.enumerations id = some guard) :
    Runs δ h (dispatch r (.object id)) h' out ↔ Allowed r δ guard id h h' out := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨g,p,kept,rfl,rfl⟩ := choice_evidence cmd
      rw [found] at kept
      cases kept
      exact ⟨p,tail⟩
  · rintro ⟨policy,run⟩
    exact .step (.enumerationChoice (policy := policy) found) run

theorem observe_write (h : Heap) (o i : ObjectId) (before after : Cell) (g : Guard)
    (observed : h.enumerations i = some g) (old : h.objects o = some before) :
    (h.set o after).enumerations i = some (g.write o before.base after.base) := by
  rw [Heap.enumerations_set,observed,old]
  rfl

theorem remains_variable (h : Heap) (o i : ObjectId) (after : Cell)
    (observed : h.enumerations i = some .varying) :
    (h.set o after).enumerations i = some .varying := by
  rw [Heap.enumerations_set,observed]
  simp only [Option.map_some]
  split <;> rfl

theorem watched_iff (r : Realm) (δ : Dispatch) (root : ObjectId)
    (ancestors : List ObjectId) (id : ObjectId) (h h' : Heap) (out : Outcome Value) :
    Allowed r δ (.watch root ancestors) id h h' out ↔
      Runs δ h (forInNext r (.object id)) h' out :=
  ⟨fun ⟨_,run⟩ => run,fun run => ⟨none,run⟩⟩

theorem reference_allowed (r : Realm) (δ : Dispatch) (guard : Guard) (id : ObjectId)
    (h h' : Heap) (out : Outcome Value)
    (run : Runs δ h (forInNext r (.object id)) h' out) :
    Allowed r δ guard id h h' out := by
  refine ⟨none,?_⟩
  cases guard <;> exact run


def Frontier.Safe (f : Frontier) : Prop :=
  (f.ready ++ f.delivered).Nodup ∧ ∀ k ∈ f.ready ++ f.delivered, k ∈ f.visited

def Frontier.start (obj : ObjectId) : Frontier := {current := some obj}

theorem Frontier.safe_start (obj : ObjectId) : (Frontier.start obj).Safe := by
  simp [Safe,start]

theorem Frontier.safe_process (f : Frontier) (safe : f.Safe) (k : JSString)
    (fresh : k ∉ f.visited) (rest : List JSString) (p : Option Property) :
    (f.process k rest p).Safe := by
  rcases safe with ⟨unique,subset⟩
  cases p with
  | none => exact ⟨unique,subset⟩
  | some p =>
    have novel : k ∉ f.ready ++ f.delivered := fun mem => fresh (subset _ mem)
    cases h : p.enumerable
    · simp only [Safe,process,h,Bool.false_eq_true,↓reduceIte]
      exact ⟨unique,fun j mem => .tail _ (subset j mem)⟩
    · simp only [Safe,process,h,↓reduceIte,List.cons_append]
      refine ⟨List.nodup_cons.mpr ⟨novel,unique⟩,?_⟩
      intro j mem
      cases mem with
      | head => exact .head _
      | tail _ mem => exact .tail _ (subset j mem)

/-- Each data-producing observation comes from an actual internal-method
invocation. The relation records no user-visible effects for manipulating
private work lists. Refreshing cannot discard an earlier snapshot. An
observable [[OwnPropertyKeys]] call can discover no new names. -/
inductive Process (δ : Dispatch) : Heap → Frontier → Heap → Frontier → Prop where
  | ownKeys (atObject : f.current = some obj) (first : f.unprocessed = none)
      (get : Runs δ h (invoke obj .ownKeys) h' (.ok keys)) :
      Process δ h f h' {f with unprocessed := some (stringKeysOnly keys)}
  | refresh (atObject : f.current = some obj) (old : f.unprocessed = some pending)
      (get : Runs δ h (invoke obj .ownKeys) h' (.ok keys))
      (unique : additions.Nodup)
      (newKeys : ∀ k ∈ additions, Key.str k ∈ keys ∧ k ∉ pending ∧ k ∉ f.visited) :
      Process δ h f h' {f with unprocessed := some (pending ++ additions)}
  | shadowed (pending : f.unprocessed = some (left ++ name :: right))
      (old : name ∈ f.visited) :
      Process δ h f h {f with unprocessed := some (left ++ right)}
  | descriptor (atObject : f.current = some obj)
      (pending : f.unprocessed = some (left ++ name :: right))
      (fresh : name ∉ f.visited) (get : Runs δ h (invoke obj (.own (.str name))) h' (.ok p)) :
      Process δ h f h' (f.process name (left ++ right) p)
  | parent (atObject : f.current = some obj) (empty : f.unprocessed = some [])
      (get : Runs δ h (invoke obj .getProto) h' (.ok proto)) :
      Process δ h f h' {f with current := proto,unprocessed := none}

theorem Process.preserves {δ : Dispatch} {h h' : Heap} {f f' : Frontier}
    (one : Process δ h f h' f') (ok : f.Safe) : f'.Safe := by
  cases one <;> try exact ok
  case descriptor fresh _ => exact Frontier.safe_process _ ok _ fresh _ _

/-- A reply may consume a queued result or complete after reaching null.
There is no end-of-iteration transition that silently drops a name.
Early loop exits need no such transition. -/
inductive Answer (δ : Dispatch) :
    Heap → Frontier → Heap → Frontier → Option JSString → Prop where
  | more (step : Process δ h f h' g) (tail : Answer δ h' g h'' last result) :
      Answer δ h f h'' last result
  | emit (ready : f.ready = left ++ name :: right) :
      Answer δ h f h {f with ready := left ++ right,delivered := name :: f.delivered} (some name)
  | done (endChain : f.current = none) (exhausted : f.unprocessed = none) (empty : f.ready = []) :
      Answer δ h f h f none

theorem Answer.preserves {δ : Dispatch} {h h' : Heap} {f f' : Frontier} {result}
    (answer : Answer δ h f h' f' result) (ok : f.Safe) : f'.Safe := by
  induction answer with
  | more step _ ih => exact ih (step.preserves ok)
  | done => exact ok
  | @emit left name right _ f ready =>
    have perm : ((left ++ right) ++ name :: f.delivered).Perm (f.ready ++ f.delivered) := by
      rw [ready,List.append_assoc,List.append_assoc,List.cons_append]
      exact List.perm_middle.append_left _
    exact ⟨perm.symm.nodup ok.1,fun k mem => ok.2 k (perm.mem_iff.mp mem)⟩

theorem Answer.no_duplicate {δ : Dispatch} {h h' : Heap} {f f' : Frontier} {result}
    (answer : Answer δ h f h' f' result) (ok : f.Safe) : f'.delivered.Nodup :=
  (List.nodup_append.mp (answer.preserves ok).1).2.1

end Ecma262.Runtime.Enumeration
