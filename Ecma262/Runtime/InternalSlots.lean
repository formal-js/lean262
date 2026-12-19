module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime

/-- A construction plan describes the four future replacements that affect
MakeBasicObject's two assertions. The replacements have not yet happened. -/
structure Overrides where
  getPrototype : Bool := false
  setPrototype : Bool := false
  isExtensible : Bool := false
  preventExtensions : Bool := false

def Overrides.valid (plan : Overrides) (names : List String) : Prop :=
  ("Prototype" ∈ names ∨ (plan.getPrototype && plan.setPrototype) = true) ∧
  ("Extensible" ∈ names ∨
    (plan.setPrototype && plan.isExtensible && plan.preventExtensions) = true)

inductive InitialSlot where
  | undefined
  | privateElements (entries : List (PrivateName × PrivateElement))
  | extensible (value : Bool)

/-- During construction [[Prototype]] can still be undefined, which is
distinct from a null prototype. This intermediate object is unobservable
by user code. The enclosing operation publishes its identity via alloc. -/
structure BasicObject where
  names : List String
  privateElements : List (PrivateName × PrivateElement)
  extensible : Option Bool
  flavor : Flavor

def makeBasicObject (names : List String) (plan : Overrides) (_assertions : plan.valid names) :
    BasicObject :=
  let slots := names ++ ["PrivateElements"]
  ⟨slots, [], if "Extensible" ∈ slots then some true else none, .ordinary⟩

def BasicObject.lookup (obj : BasicObject) (name : String) : Option InitialSlot := do
  guard (name ∈ obj.names)
  if name = "PrivateElements" then return .privateElements obj.privateElements
  if name = "Extensible" then return .extensible (← obj.extensible)
  return .undefined

def ordinarySkeleton (extra : List String) : BasicObject :=
  makeBasicObject ("Prototype" :: "Extensible" :: extra) {} (by simp [Overrides.valid])

/-- All remaining additional slots start out present and undefined. -/
def ordinaryWithSlots (proto : Option ObjectId) (extra : List String) : Cell :=
  let obj := ordinarySkeleton extra
  {base := {Ordinary.create proto with extensible := obj.extensible.getD false},
   privateElements := obj.privateElements, flavor := obj.flavor,
   undefinedSlots := extra.filter (fun s => s != "Prototype" && s != "Extensible" && s != "PrivateElements")}

def ordinaryObjectCreateWithSlots (proto : Option ObjectId) (extra : List String) :
    Program ObjectId := alloc (ordinaryWithSlots proto extra)

/-- Every name passed to RequireInternalSlot by this edition. -/
inductive RequiredSlot where
  | ArrayBufferData | ArrayBufferMaxByteLength | AsyncDisposableState
  | AsyncGeneratorContext | AsyncGeneratorQueue | AsyncGeneratorState
  | Cells | DataView | DateValue | DisposableState | GeneratorBrand | GeneratorState
  | Iterated | MapData | RegExpMatcher | SetData | TypedArrayName | UnderlyingIterators
  | WeakMapData | WeakRefTarget | WeakSetData
  deriving DecidableEq, Repr

def RequiredSlot.name : RequiredSlot → String
  | .ArrayBufferData => "ArrayBufferData"
  | .ArrayBufferMaxByteLength => "ArrayBufferMaxByteLength"
  | .AsyncDisposableState => "AsyncDisposableState"
  | .AsyncGeneratorContext => "AsyncGeneratorContext"
  | .AsyncGeneratorQueue => "AsyncGeneratorQueue"
  | .AsyncGeneratorState => "AsyncGeneratorState"
  | .Cells => "Cells"
  | .DataView => "DataView"
  | .DateValue => "DateValue"
  | .DisposableState => "DisposableState"
  | .GeneratorBrand => "GeneratorBrand"
  | .GeneratorState => "GeneratorState"
  | .Iterated => "Iterated"
  | .MapData => "MapData"
  | .RegExpMatcher => "RegExpMatcher"
  | .SetData => "SetData"
  | .TypedArrayName => "TypedArrayName"
  | .UnderlyingIterators => "UnderlyingIterators"
  | .WeakMapData => "WeakMapData"
  | .WeakRefTarget => "WeakRefTarget"
  | .WeakSetData => "WeakSetData"

/-- Iterator helpers have a specialized representation of their
generator slots. A cleared WeakRef and a detached
buffer retain their slots. No proxy operation or property lookup occurs. -/
def Cell.typedSlot (c : Cell) : RequiredSlot → Bool
  | .ArrayBufferData => c.buffer.isSome
  | .ArrayBufferMaxByteLength => (c.buffer.bind (·.maxByteLength)).isSome
  | .AsyncDisposableState => c.asyncDisposable.isSome
  | .AsyncGeneratorContext | .AsyncGeneratorQueue | .AsyncGeneratorState =>
    c.generatorSlots.any (·.asynchronous)
  | .Cells => c.finalization.isSome
  | .DataView => c.dataView.isSome
  | .DateValue => c.dateValue.isSome
  | .DisposableState => c.disposable.isSome
  | .GeneratorBrand => c.generatorSlots.isSome || c.helper.isSome
  | .GeneratorState => c.generatorSlots.any (!·.asynchronous) || c.helper.isSome
  | .Iterated => c.wrappedIterator.isSome
  | .MapData => c.mapStorage.isSome
  | .RegExpMatcher => c.regExpMatcher
  | .SetData => c.setStorage.isSome
  | .TypedArrayName => c.typedArray.isSome || c.pendingTyped.isSome
  | .UnderlyingIterators => c.helper.isSome
  | .WeakMapData => c.weakMapStorage.isSome
  | .WeakRefTarget => c.weakRefTarget.isSome
  | .WeakSetData => c.weakSetStorage.isSome

def Cell.hasInternalSlot (c : Cell) (slot : RequiredSlot) : Bool :=
  c.typedSlot slot || c.undefinedSlots.contains slot.name

/-- #sec-getgeneratorkind steps 3–5. No assumptions about the
representation of the generator, its brand or its state. -/
theorem Heap.generatorKind_live {h : Heap} {ctx : ExecutionContext}
    {g : ObjectId} {c : Cell} (active : h.contexts.head? = some ctx)
    (gen : ctx.generator = some g) (live : h.objects g = some c) :
    h.generatorKind = some (c.hasInternalSlot .AsyncGeneratorState) := by
  unfold Heap.generatorKind
  rw [active]
  simp [gen,live,Cell.hasInternalSlot,Cell.typedSlot,RequiredSlot.name]


def requireInternalSlot (v : Value) (slot : RequiredSlot) : Program Unit := do
  let .object obj := v | .raise .typeError
  unless (← read obj).hasInternalSlot slot do return ← .raise .typeError

theorem makeBasicObject_domain (names : List String) (plan : Overrides) (ok : plan.valid names)
    (name : String) :
    (makeBasicObject names plan ok |>.lookup name).isSome = true ↔
      name ∈ names ∨ name = "PrivateElements" := by
  by_cases mem : name ∈ names ++ ["PrivateElements"]
  · by_cases ext : name = "Extensible"
    · subst name
      simp [BasicObject.lookup,makeBasicObject,mem,guard, show "Extensible" ∈ names by simpa using mem]
    · simp [BasicObject.lookup,makeBasicObject,guard,ext,mem]
      split <;> simp_all
  · simp at mem
    simp [BasicObject.lookup,makeBasicObject,guard,mem]

theorem ordinary_with_slots_allocates (δ : Dispatch) (h : Heap) (proto : Option ObjectId)
    (extra : List String) (fresh : h.objects o = none) :
    Runs δ h (ordinaryObjectCreateWithSlots proto extra) (h.set o (ordinaryWithSlots proto extra))
      (.ok o) := .step (.alloc fresh) .done

theorem require_present (δ : Dispatch) (h : Heap) (found : h.objects o = some c)
    (present : c.hasInternalSlot slot = true) :
    Runs δ h (requireInternalSlot (.object o) slot) h (.ok ()) := by
  refine .step (.read found) ?_
  simp [present,Program.done,Program.bind,pure]
  exact .done

theorem require_absent (δ : Dispatch) (h : Heap) (found : h.objects o = some c)
    (absent : c.hasInternalSlot slot = false) :
    Runs δ h (requireInternalSlot (.object o) slot) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp [absent,Program.bind]
  exact .done

end Ecma262.Runtime
