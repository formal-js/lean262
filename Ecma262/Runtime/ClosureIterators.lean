module

public import Ecma262.Runtime.Generator
public import Ecma262.Runtime.StringIterator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClosureIterators
open Collections

/-- The brand is the literal intrinsic name, not the prototype's object
identity or its Symbol.toStringTag string. It agrees across realms. -/
inductive Kind where
  | string | map | set
  deriving DecidableEq

def brand : Kind → JSString
  | .string => lit "%StringIteratorPrototype%"
  | .map => lit "%MapIteratorPrototype%"
  | .set => lit "%SetIteratorPrototype%"

def prototype (r : Realm) : Kind → ObjectId
  | .string => r.stringIteratorProto
  | .map => r.mapIteratorProto
  | .set => r.setIteratorProto

theorem brand_eq (a b : Kind) : brand a = brand b ↔ a = b := by
  cases a <;> cases b <;> decide

abbrev Step := Program (Nat ⊕ Completion)

/-- Perform ? GeneratorYield(...). In these three closures a normal
resumption has no consumer. The new index is already captured when
control passes to the caller. An abrupt completion is propagated. -/
def continueAt (position : Nat) : Outcome Value → Step
  | .ok _ => .done (.inl position)
  | .error e => .fail e

def emit (r : Realm) (position : Nat) (value : Value) : Step := do
  let result ← createIterResultObject r value false
  .step (.yieldValue (.object result)) (continueAt position)

def stringBody (r : Realm) (s : JSString) (i : Nat) : Step := do
  let some (units,j) := stringStep s i | return .inr (.normal none)
  emit r j (.string (← buildString units))

/-- Between two yields there are no observable operations while
advancing over empty slots. The saved index counts those slots too. -/
def firstLive (i : Nat) : Entries α → Option (Value × α × Nat)
  | [] => none
  | none :: rest => firstLive (i+1) rest
  | some (k,v) :: _ => some (k,v,i+1)

/-- Each non-empty result identifies exactly the skipped empty slots,
the next live entry, and the absolute index after it. -/
theorem firstLive_spec (i : Nat) (xs : Entries α) (k : Value) (v : α) (j : Nat) :
    firstLive i xs = some (k,v,j) ↔
      ∃ n tail, xs = List.replicate n none ++ some (k,v) :: tail ∧ j = i+n+1 := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨n,tail,h,_⟩
      cases n <;> simp [List.replicate_succ] at h
  | cons x xs ih =>
    rcases x with _ | ⟨k',v'⟩
    · rw [firstLive,ih]
      constructor
      · rintro ⟨n,tail,h,eq⟩
        exact ⟨n+1,tail,by simp [h,List.replicate_succ],by omega⟩
      · rintro ⟨n,tail,h,eq⟩
        cases n with
        | zero => simp at h
        | succ n =>
          exact ⟨n,tail,by simpa [List.replicate_succ] using h,by omega⟩
    · constructor
      · intro h
        cases h
        exact ⟨0,xs,rfl,rfl⟩
      · rintro ⟨n,tail,h,eq⟩
        cases n with
        | zero =>
          simp at h
          rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
          subst j
          rfl
        | succ => simp [List.replicate_succ] at h

theorem firstLive_none (i : Nat) (xs : Entries α) :
    firstLive i xs = none ↔ ∀ x ∈ xs, x = none := by
  induction xs generalizing i with
  | nil => simp [firstLive]
  | cons x xs ih =>
    rcases x with _ | ⟨k,v⟩ <;> simp [firstLive,ih]

/-- The closure captures a read of the live slot, never a snapshot of
the collection. Rereading the slot after each suspension observes the
current entry count and all intervening replacements and deletions. -/
def keyedBody (r : Realm) (load : Program (Entries α))
    (project : Value → α → Program Value) (i : Nat) : Step := do
  let entries ← load
  let some (k,v,j) := firstLive i (entries.drop i) | return .inr (.normal none)
  emit r j (← project k v)

def mapResult (r : Realm) (kind : IterKind) (k v : Value) : Program Value := do
  match kind with
  | .key => return k
  | .value => return v
  | .pair => return .object (← createArrayFromList r [k,v])

def setResult (r : Realm) (pairs : Bool) (k : Value) (_ : Unit) : Program Value := do
  if pairs then return .object (← createArrayFromList r [k,k])
  return k

def mapBody (r : Realm) (obj : ObjectId) (kind : IterKind) : Nat → Step :=
  keyedBody r (mapEntries obj) (mapResult r kind)

def setBody (r : Realm) (obj : ObjectId) (pairs : Bool) : Nat → Step :=
  keyedBody r (setEntries obj) (setResult r pairs)

/-- The saved position is absolute. The compiled iterator seeks that
position in the current slot tree on every resumption. -/
private def seekEntry (s : CollectionCost.Storage α) (i : Nat) : Option (Value × α × Nat) :=
  match s.next (.active i) with
  | (some (k,v),.active j) => some (k,v,j)
  | _ => none

private theorem seekEntry_eq (s : CollectionCost.Storage α) (i : Nat) :
    seekEntry s i = firstLive i (s.view.drop i) := by
  rw [seekEntry,CollectionCost.Storage.next_eq,Collections.next]
  generalize s.view.drop i = xs
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rcases a with _ | ⟨k,v⟩
    · exact ih (i+1)
    · rfl

private def indexedBody (r : Realm) (load : Program (CollectionCost.Storage α))
    (project : Value → α → Program Value) (i : Nat) : Step := do
  let s ← load
  let some (k,v,j) := seekEntry s i | return .inr (.normal none)
  emit r j (← project k v)

def mapBodyIndexed (r : Realm) (obj : ObjectId) (kind : IterKind) : Nat → Step :=
  indexedBody r (mapIndex obj) (mapResult r kind)

def setBodyIndexed (r : Realm) (obj : ObjectId) (pairs : Bool) : Nat → Step :=
  indexedBody r (setIndexData obj) (setResult r pairs)

@[csimp] theorem mapBody_eq : mapBody = mapBodyIndexed := by
  funext r o kind i
  simp only [mapBody,mapBodyIndexed,keyedBody,indexedBody,mapIndex_bind,seekEntry_eq]
  rfl

@[csimp] theorem setBody_eq : setBody = setBodyIndexed := by
  funext r o pairs i
  simp only [setBody,setBodyIndexed,keyedBody,indexedBody,setIndex_bind,seekEntry_eq]
  rfl

private def create (r : Realm) (kind : Kind) (body : Nat → Step) : Program Value := do
  let g ← createIteratorFromClosure (Program.repeatFrom 0 body) (some (brand kind)) (prototype r kind)
  return .object g

def stringIter (r : Realm) (recv : Value) : Program Value := do
  let text ← StringFn.coerce r recv
  create r .string (stringBody r text)

/-- The constructors passed to the keyed methods run only after their
receiver and MapData or SetData slot checks. -/
def mapMethod (r : Realm) (method : MapMethod) (recv : Value) (args : List Value) :
    Program Value :=
  mapMethodWith (fun r obj kind => create r .map (mapBody r obj kind)) r method recv args

def setMethod (r : Realm) (method : SetMethod) (recv : Value) (args : List Value) :
    Program Value :=
  setMethodWith (fun r obj pairs => create r .set (setBody r obj pairs)) r method recv args

def createMapIterator (r : Realm) (recv : Value) (kind : IterKind) : Program Value :=
  mapMethod r (.iter kind) recv []

def createSetIterator (r : Realm) (recv : Value) (pairs : Bool) : Program Value :=
  setMethod r (.iter pairs) recv []

/-- Continuations saved by GeneratorStart and at each GeneratorYield
respectively. Here the unused normal input to GeneratorResume can be
erased. There is no erasure of abrupt completions. -/
def ignoresNormal (k : Outcome Value → Statement) : Prop := ∀ u v, k (.ok u) = k (.ok v)

def afterYield (body : Nat → Step) (index : Nat) (input : Outcome Value) : Statement :=
  resumeLoop (continueAt index input) body .endWith

theorem start_ignores (body : Nat → Step) :
    ignoresNormal (fun _ => Program.repeatFrom 0 body) := fun _ _ => rfl

theorem yield_ignores (body : Nat → Step) (index : Nat) :
    ignoresNormal (afterYield body index) := fun _ _ => rfl

theorem yield_continues (body : Nat → Step) (index : Nat) (v : Value) :
    afterYield body index (.ok v) = Program.repeatFrom index body := rfl

theorem yield_abrupt (body : Nat → Step) (index : Nat) (e : Abrupt) :
    afterYield body index (.error e) = .fail e := rfl

private def driveStable (δ : Dispatch) (h h' : Heap) : Command α → Outcome α → Prop
  | .driveGenerator g input, result =>
    ∀ frame, h.generators g = some frame → ignoresNormal frame.resume →
      ∀ u v, input = .ok u → Executes δ h (.driveGenerator g (.ok v)) h' result
  | _, _ => True

private theorem driveStable_of_executes {δ : Dispatch} {h h' : Heap}
    {cmd : Command α} {result : Outcome α} (run : Executes δ h cmd h' result) :
    driveStable δ h h' cmd result := by
  cases run <;> try trivial
  case generatorFinish found exec =>
    intro frame saved erased u v eq
    rw [saved] at found
    cases found
    rw [eq,erased u v] at exec
    exact .generatorFinish saved exec
  case generatorPause found exec stack =>
    intro frame saved erased u v eq
    rw [saved] at found
    cases found
    rw [eq,erased u v] at exec
    exact .generatorPause saved exec stack

/-- Only the normal input to the saved frame is unused. In particular,
the command's execution relation is unchanged by its representative. -/
theorem drive_ignores {δ : Dispatch} {h h' : Heap} {g : ObjectId} {frame : GeneratorFrame}
    (saved : h.generators g = some frame) (erased : ignoresNormal frame.resume)
    (u v : Value) (result : Outcome GeneratorResult)
    (run : Executes δ h (.driveGenerator g (.ok u)) h' result) :
    Executes δ h (.driveGenerator g (.ok v)) h' result :=
  driveStable_of_executes run frame saved erased u v rfl

/-- GeneratorResume(this, ~empty~, brand). The representation of the
unused input is justified by start_ignores, yield_ignores and drive_ignores.
The final result object is allocated in the resumer's realm. -/
def next (r : Realm) (kind : Kind) (recv : Value) : Program Value :=
  generatorResume r recv .undefined (some (brand kind))

end Ecma262.Runtime.ClosureIterators
