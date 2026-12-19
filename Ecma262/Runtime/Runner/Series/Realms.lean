module

public import Ecma262.Runtime.Runner.Series
public import Ecma262.Runtime.HostLayer.Builtins

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Realms
open HostLayer.Builtins StandardObjects
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

/-- Realm-specific named objects occupy offsets 1 through 129 following
the host handle. The initial realm occupies the block starting at zero. -/
def child (p : RealmLayout.Policies) (handle : ObjectId) : Realm :=
  RealmLayout.realm p (handle.id+1)

theorem separate_allocations (p : RealmLayout.Policies) (i j : Nat) (s : RealmLayout.Slot) :
    (s.get (child p ⟨1000*i⟩)).id ≠ 1000*j := by
  unfold child
  have bounds := RealmLayout.assigned p (1000*i+1) s
  change (s.get (RealmLayout.realm p (1000*i+1))).id ≠ 1000*j
  omega

theorem separate_children (p : RealmLayout.Policies) (i j : Nat) (lt : i < j)
    (x y : RealmLayout.Slot) :
    x.get (child p ⟨1000*i⟩) ≠ y.get (child p ⟨1000*j⟩) := by
  apply RealmLayout.separate
  change 1000*i+1+129 ≤ 1000*j+1
  omega

/-- Test262 evalScript takes a String and preserves Script parse errors,
thrown values and normal completion values as three different paths. -/
def eval (r : Realm) (source : JSString) : Program Value := do
  match ← script r (.string source) with
  | .error es => .fail (.thrown (.object es.first))
  | .ok (.normal (some value)) => return value
  | .ok (.throw value) => .fail (.thrown value)
  | _ => required none

def evalDefinition (r : Realm) : Definition where
  realm := r
  name := lit "evalScript"
  length := 1
  finite := by decide
  constructor := false
  asynchronous := false
  algorithm := fun _ _ args => match args with
    | .string text :: _ => eval r text
    | _ => .raise .typeError

def detachDefinition (r : Realm) : Definition where
  realm := r
  name := lit "detachArrayBuffer"
  length := 1
  finite := by decide
  constructor := false
  asynchronous := false
  algorithm := fun _ _ args => do
    let .object obj :: _ := args | .raise .typeError
    detachArrayBuffer obj
    return .undefined

/-- Test262's `$262.IsHTMLDDA` is one host object with the [[IsHTMLDDA]]
internal slot (B.3.6). It lives at an identity below the runner's first
allocation candidate and outside every realm block, so no ECMAScript
allocation can receive it. The realm options mark exactly this identity. -/
def htmlDDA : ObjectId := ⟨999⟩

def htmlDDAEnabled (r : Realm) : Bool :=
  r.options.web.enabled && r.options.web.hasIsHTMLDDA htmlDDA

/-- Called with no arguments or with the empty String, it returns null as
the Test262 host interface requires. Other calls return undefined. -/
def htmlDDADefinition (r : Realm) : Definition where
  realm := r
  name := lit "IsHTMLDDA"
  length := 0
  finite := by decide
  constructor := false
  asynchronous := false
  algorithm := fun _ _ args => match args with
    | [] => return .null
    | .string text :: _ => return if text.val.isEmpty then .null else .undefined
    | _ => return .undefined

def cell (r : Realm) : Cell :=
  let base := (Ordinary.create (some r.functionProto)).put lengthKey
    (metadata (.number (Number.ofInt 0)))
  {base := base.put (key "name") (metadata (.string (lit "createRealm"))),
   initialName := some (lit "createRealm"),flavor := .hostExotic,callable := true,
   constructor := false,realm := some r}

/-- Only the synchronous realm portion of the Test262 API is installed.
The same API is available recursively on the new global. -/
def publish (r : Realm) (handle : ObjectId) : Program Unit := do
  let create ← alloc (cell r)
  createDataPropertyOrThrow handle (key "global") (.object r.globalObject)
  createDataPropertyOrThrow handle (key "createRealm") (.object create)
  let evaluate ← alloc (evalDefinition r).cell
  let detach ← alloc (detachDefinition r).cell
  createDataPropertyOrThrow handle (key "evalScript") (.object evaluate)
  createDataPropertyOrThrow handle (key "detachArrayBuffer") (.object detach)
  if htmlDDAEnabled r then
    createDataPropertyOrThrow handle (key "IsHTMLDDA") (.object htmlDDA)
  createNonEnumerableDataPropertyOrThrow r.globalObject (key "$262") (.object handle)

def initializeChild (p : RealmLayout.Policies) (handle : ObjectId) : Program Value := do
  let r := child p handle
  initializeHostDefinedRealm r
  checkSuccess (invoke handle (.setProto (some r.objectProto)))
  publish r handle
  return .object handle

def create (p : RealmLayout.Policies) : Program Value := do
  let handle ← ordinaryObjectCreate none
  let before ← Program.issue .contexts
  let outcome ← (initializeChild p handle).capture
  Program.issue (.replaceContexts before)
  Program.endWith outcome

def definition (p : RealmLayout.Policies) (r : Realm) : Definition where
  realm := r
  name := lit "createRealm"
  length := 0
  finite := by decide
  constructor := false
  asynchronous := false
  algorithm := fun _ _ _ => create p

theorem cell_spec (p : RealmLayout.Policies) (r : Realm) :
    cell r = (definition p r).cell := rfl

/-- The original name and realm are internal slots, independent of
the function's public name descriptor and the caller's global object. -/
def host (p : RealmLayout.Policies) : Host :=
  {isolatedHost p.agentSignifier p.agentCanSuspend with
    ordinaryGetPrototypeOf := fun _ => true
    methods := fun {_} _ o c m =>
      match c.realm with
      | none => none
      | some r =>
        if c.initialName == some (lit "evalScript") then (evalDefinition r).method o c m
        else if c.initialName == some (lit "detachArrayBuffer") then (detachDefinition r).method o c m
        else if c.initialName == some (lit "createRealm") then (definition p r).method o c m
        else if c.initialName == some (lit "IsHTMLDDA") then (htmlDDADefinition r).method o c m
        else none}

def prefixProgram (r : Realm) (libs : List SourceText) : Program Bool := do
  initializeHostDefinedRealm r
  -- The marked identity is live before any Script runs (Fields.Reserved).
  if htmlDDAEnabled r then Program.issue (.newIntrinsic htmlDDA (htmlDDADefinition r).cell)
  let handle ← ordinaryObjectCreate (some r.objectProto)
  publish r handle
  load r libs

abbrev Setup (p : RealmLayout.Policies) (libs : List SourceText) :=
  Search (Runs (dispatch (RealmLayout.realm p) (host p)) empty
    (prefixProgram (RealmLayout.realm p) libs))

def prepare (p : RealmLayout.Policies) (libs : List SourceText) (budget fuel : Nat) :
    Setup p libs :=
  let r := RealmLayout.realm p
  evaluateWith _ (frames r (host p)) fuel {gap := 999, reader := chartReader budget}
    empty (prefixProgram r libs)

def run (p : RealmLayout.Policies) (libraries : List SourceText)
    (setup : Setup p libraries) (text : SourceText) (fuel : Nat) :=
  let r := RealmLayout.realm p
  Waiters.checkRuns (δ := dispatch r (host p)) rfl <|
    follow setup fuel (lastScript r text) (frames r (host p))

end Ecma262.Runtime.Runner.Series.Realms
