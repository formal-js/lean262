module

public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.Primitives
public import Ecma262.Runtime.DateParse
public import Ecma262.Runtime.Errors
public import Ecma262.Runtime.ArrayBuffer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Instances
variable {δ : Dispatch} {h mid final : Heap} {o : ObjectId} {c : Cell} {r : Realm}
set_option maxRecDepth 4096

/-- Allocation returns a previously unused identity and extends the
object store at exactly that identity, even in the presence of host code
in earlier operations. -/
private def Allocation (h : Heap) : {α : Type} → Command α → Heap → Outcome α → Prop
  | _, .newObject cell, after, .ok id => h.objects id = none ∧ after = h.set id cell
  | _, .newObject _, _, .error _ => False
  | _, _, _, _ => True

private theorem allocates {op : Command α} (step : Executes δ h op final result) :
    Allocation h op final result := by
  cases step <;> try exact True.intro
  case alloc fresh => exact ⟨fresh,rfl⟩

theorem alloc_iff : Runs δ h (alloc c) final (.ok o) ↔
    h.objects o = none ∧ final = h.set o c := by
  constructor
  · intro run
    cases run with
    | step exec done => cases done; exact allocates exec
  · rintro ⟨fresh,rfl⟩
    exact .step (.alloc fresh) .done

theorem constructor_iff {target : ObjectId} {fallback : Realm → ObjectId}
    {slots : List String} :
    Runs δ h (ordinaryCreateFromConstructor r target fallback slots) final (.ok o) ↔
    ∃ k proto, Runs δ h (getPrototypeFromConstructor r target fallback) k (.ok proto) ∧
      k.objects o = none ∧ final = k.set o (ordinaryWithSlots (some proto) slots) := by
  unfold ordinaryCreateFromConstructor
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.question_iff]
  simp only [ordinaryObjectCreateWithSlots,alloc_iff,reduceCtorEq,
    and_false,exists_false,or_false]

theorem requested_slot (name : RequiredSlot) (names : List String)
    (present : name.name ∈ names) (p : Option ObjectId) :
    (ordinaryWithSlots p names).hasInternalSlot name = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.contains_iff_mem.mpr
  refine List.mem_filter.mpr ⟨present,?_⟩
  cases name <;> decide

theorem initialized (cell : Cell) (names : List String) (slot : String) :
    slot ∈ (cell.initializeSlots names).undefinedSlots ↔
      slot ∈ cell.undefinedSlots ∧ slot ∉ names := by
  simp [Cell.initializeSlots]

def FreshOrdinary (c : Cell) (proto : ObjectId) : Prop :=
  c.flavor = .ordinary ∧ c.base.prototype = some proto ∧ c.base.extensible = true ∧
  (∀ key, c.base.own key = none) ∧ c.base.order = [] ∧ c.privateElements = [] ∧
  c.callable = false ∧ c.constructor = false

theorem skeleton (proto : ObjectId) (names : List String) :
    FreshOrdinary (ordinaryWithSlots (some proto) names) proto :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

theorem plain (r : Realm) (fn : ObjectId) (nullish : v = .null ∨ v = .undefined)
    (call : nt = none ∨ nt = some fn) (fresh : h.objects o = none) :
    let cell := ordinaryWithSlots (some r.objectProto) []
    Runs δ h (ObjectFn.constructor r fn nt v) (h.set o cell) (.ok (.object o)) ∧
    FreshOrdinary cell r.objectProto := by
  refine ⟨?_,skeleton _ _⟩
  rcases call with rfl|rfl <;> rcases nullish with rfl|rfl <;>
    simp only [ObjectFn.constructor,ne_eq,not_true_eq_false,ite_false] <;>
    exact .step (.alloc fresh) .done

def value : Box → Value
  | .number n => .number n
  | .boolean b => .boolean b
  | .bigint z => .bigint z
  | .symbol s => .symbol s

def prototype (r : Realm) : Box → ObjectId
  | .number _ => r.numberProto
  | .boolean _ => r.booleanProto
  | .bigint _ => r.bigintProto
  | .symbol _ => r.symbolProto

def wrapper (proto : ObjectId) (box : Box) : Cell :=
  {base := Ordinary.create (some proto),primitive := some box}

def unbox (box : Box) (v : Value) : Program Value := do
  match box with
  | .number _ => return .number (← thisNumberValue v)
  | .boolean _ => return .boolean (← thisBooleanValue v)
  | .bigint _ => return .bigint (← thisBigIntValue v)
  | .symbol _ => return .symbol (← thisSymbolValue v)

theorem toObject_iff (r : Realm) (x : Box) :
    Runs δ h (toObject r (value x)) final (.ok o) ↔
      h.objects o = none ∧ final = h.set o (wrapper (prototype r x) x) := by
  cases x <;> exact alloc_iff

theorem unbox_primitive (x : Box) (slot : c.primitive = some x)
    (found : h.objects o = some c) :
    Runs δ h (unbox x (.object o)) h (.ok (value x)) := by
  cases x <;> refine .step (.read found) ?_ <;> simp only [Program.bind,slot] <;> exact .done

theorem wrapper_roundtrip (r : Realm) (x : Box)
    (run : Runs δ h (toObject r (value x)) final (.ok o)) :
    ∃ obj, final.objects o = some obj ∧ FreshOrdinary obj (prototype r x) ∧
      obj.primitive = some x ∧ Runs δ final (unbox x (.object o)) final (.ok (value x)) := by
  obtain ⟨_,rfl⟩ := (toObject_iff r x).mp run
  exact ⟨_,Heap.get_set ..,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,
    unbox_primitive x rfl (Heap.get_set ..)⟩

theorem boxed_with_prototype (x : Box) {target : ObjectId} {fallback : Realm → ObjectId}
    (inheritance : Runs δ h (getPrototypeFromConstructor r target fallback) mid (.ok proto))
    (fresh : mid.objects o = none) :
    let initial := ordinaryWithSlots (some proto) [x.slot]
    Runs δ h (boxed r target fallback x)
      ((mid.set o initial).set o (wrapper proto x)) (.ok o) := by
  intro initial
  have first : Runs δ h (ordinaryCreateFromConstructor r target fallback [x.slot])
      (mid.set o initial) (.ok o) := constructor_iff.mpr ⟨_,_,inheritance,fresh,rfl⟩
  apply Runs.bind_normal first
  cases x <;> exact .step (.read (Heap.get_set ..)) (.step (.write (Heap.get_set ..)) .done)

def dateCell (proto : ObjectId) (time : Number) : Cell :=
  {base := Ordinary.create (some proto),dateValue := some time}

theorem date_instance (r : Realm) (nt : ObjectId) (args : List Value)
    (input : Runs δ h (dateInput r args) h₁ (.ok time))
    (inheritance : Runs δ h₁ (getPrototypeFromConstructor r nt Realm.dateProto) mid (.ok proto))
    (fresh : mid.objects o = none) :
    let initial := ordinaryWithSlots (some proto) ["DateValue"]
    let cell := dateCell proto time
    let after := (mid.set o initial).set o cell
    Runs δ h (dateConstructor r nt args) after (.ok o) ∧
    FreshOrdinary cell proto ∧ after.objects o = some cell ∧
    Runs δ after (DateFn.requireDate (.object o)) after (.ok (o,time)) ∧
    ObjectProto.builtinTag cell false = lit "Date" := by
  intro initial cell after
  have created : Runs δ h₁ (ordinaryCreateFromConstructor r nt Realm.dateProto ["DateValue"])
      (mid.set o initial) (.ok o) := constructor_iff.mpr ⟨_,_,inheritance,fresh,rfl⟩
  refine ⟨?_,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,Heap.get_set ..,
    .step (.read (Heap.get_set ..)) .done,rfl⟩
  unfold dateConstructor
  apply Runs.bind_normal input
  apply Runs.bind_normal created
  exact .step (.read (Heap.get_set ..)) (.step (.write (Heap.get_set ..)) .done)

/-- The four constructor algorithms share the slot and prototype phase.
The following steps keep message coercion, the optional cause, the two
SuppressedError fields, and AggregateError iteration in source order. -/
def initializeError (r : Realm) (kind : ErrorKind) (args : List Value) (obj : ObjectId) :
    Program ObjectId := do
  let message := argument args (kind.arity - 1)
  if message ≠ .undefined then
    let s ← interpret (toJSString r.options message)
    createNonEnumerableDataPropertyOrThrow obj (key "message") (.string s)
  match kind with
  | .suppressed => installSuppressed obj (argument args 0) (argument args 1)
  | _ =>
    installErrorCause obj (argument args kind.arity)
    if kind = .aggregate then
      let it ← getSyncIterator r (argument args 0)
      let a ← createArrayFromList r (← it.toList r)
      createNonEnumerableDataPropertyOrThrow obj (key "errors") (.object a)
  return obj

theorem error_construction (r : Realm) (active : ObjectId) (target : Option ObjectId)
    (kind : ErrorKind) (args : List Value) :
    Runs δ h (errorConstructor r active target kind args) final (.ok o) ↔
    ∃ k proto obj, Runs δ h (getPrototypeFromConstructor r (target.getD active)
      (fun realm => realm.errorProto kind)) k (.ok proto) ∧ k.objects obj = none ∧
      Runs δ (k.set obj (errorCell proto)) (initializeError r kind args obj) final (.ok o) := by
  change Runs δ h (Program.bind (getPrototypeFromConstructor r (target.getD active)
    (fun realm => realm.errorProto kind)) (fun proto =>
      Program.bind (alloc (errorCell proto)) (initializeError r kind args))) final (.ok o) ↔ _
  simp only [Conventions.question_iff,alloc_iff,reduceCtorEq,and_false,exists_false,or_false]
  constructor
  · rintro ⟨k,proto,found,_,obj,⟨fresh,rfl⟩,rest⟩
    exact ⟨k,proto,obj,found,fresh,rest⟩
  · rintro ⟨k,proto,obj,found,fresh,rest⟩
    exact ⟨k,proto,found,_,obj,⟨fresh,rfl⟩,rest⟩

/-- [[ErrorData]] has one possible value, undefined. Its representation
records presence. No own property or prototype is consulted by IsError. -/
theorem error_instance (proto : ObjectId) (o : ObjectId) (δ : Dispatch) (h : Heap) :
    let cell := errorCell proto
    let after := h.set o cell
    FreshOrdinary cell proto ∧ cell.errorData = true ∧
    ObjectProto.builtinTag cell false = lit "Error" ∧
    Runs δ after (isError (.object o)) after (.ok true) :=
  ⟨⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.step (.read (Heap.get_set ..)) .done⟩

theorem error_test (found : h.objects o = some c) :
    Runs δ h (isError (.object o)) h (.ok c.hasErrorData) := .step (.read found) .done

theorem buffer_allocation (shared variableLength : Bool) (proto : ObjectId) :
    let initial := ordinaryWithSlots (some proto) (bufferSlotNames shared variableLength)
    initial.hasInternalSlot .ArrayBufferData = true ∧
    initial.hasInternalSlot .ArrayBufferMaxByteLength = variableLength ∧
    initial.buffer = none := by
  cases shared <;> cases variableLength <;> exact ⟨rfl,rfl,rfl⟩

end Ecma262.Runtime.Instances
