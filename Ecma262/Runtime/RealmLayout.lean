module

public import Ecma262.Runtime.Intrinsic
public import Ecma262.Runtime.Primitives

@[expose] public section

namespace Ecma262.Runtime.RealmLayout

/-- A layout fixes addresses, never mathematical or host policy choices.
A caller can use the standard defaults below or supply its own choices. -/
structure Policies where
  hostDefined : Option Nat := none
  agentSignifier : Nat := 0
  /-- AgentCanSuspend() for the surrounding agent. The host decides it. -/
  agentCanSuspend : Bool := true
  browser : Bool := false
  web : Value.WebCompat
  roundUp : NumericText.Choice
  parseIntPolicy : ParseIntPolicy := {}
  localeStringPolicy : LocaleStringPolicy := {}
  localeFormatPolicy : LocaleFormatPolicy
  localizedListSeparator : JSString := ⟨[44],by decide⟩
  timeZone : TimeZone.System := TimeZone.utcOnly
  timeZoneName : Number → Option JSString := fun _ => none
  dateFallback : JSString → Option Date.Time := fun _ => none
  mathPolicy : MathPolicy
  power : Number → Number → Number

/-- Object addresses reserved in addition to the global and the
well-known intrinsics. Includes the dotted prototype references and
the two Legacy globals even when a realm does not expose them. -/
inductive Extra where
  | generatorNext
  | asyncGeneratorFunctionProto
  | generatorFunctionProto
  | promiseProto
  | finalizationRegistryProto
  | weakMapProto
  | weakRefProto
  | weakSetProto
  | asyncDisposableStackProto
  | disposableStackProto
  | arrayBufferProto
  | sharedArrayBufferProto
  | typedArrayProto
  | bigInt64ArrayProto
  | bigUint64ArrayProto
  | float16ArrayProto
  | float32ArrayProto
  | float64ArrayProto
  | int8ArrayProto
  | int16ArrayProto
  | int32ArrayProto
  | uint8ArrayProto
  | uint8ClampedArrayProto
  | uint16ArrayProto
  | uint32ArrayProto
  | dataViewProto
  | aggregateErrorProto
  | errorProto
  | evalErrorProto
  | rangeErrorProto
  | referenceErrorProto
  | suppressedErrorProto
  | syntaxErrorProto
  | typeErrorProto
  | uriErrorProto
  | objectToString
  | arrayValues
  | mapProto
  | setProto
  | iteratorProto
  | objectProto
  | asyncFunctionProto
  | functionProto
  | booleanProto
  | dateProto
  | regExpProto
  | numberProto
  | stringProto
  | bigintProto
  | symbolProto
  | arrayProto
  | escape
  | unescape
  deriving DecidableEq

def extras : List Extra := [
  .generatorNext, .asyncGeneratorFunctionProto, .generatorFunctionProto, .promiseProto,
  .finalizationRegistryProto, .weakMapProto, .weakRefProto, .weakSetProto,
  .asyncDisposableStackProto, .disposableStackProto, .arrayBufferProto, .sharedArrayBufferProto,
  .typedArrayProto, .bigInt64ArrayProto, .bigUint64ArrayProto, .float16ArrayProto,
  .float32ArrayProto, .float64ArrayProto, .int8ArrayProto, .int16ArrayProto,
  .int32ArrayProto, .uint8ArrayProto, .uint8ClampedArrayProto, .uint16ArrayProto,
  .uint32ArrayProto, .dataViewProto, .aggregateErrorProto, .errorProto,
  .evalErrorProto, .rangeErrorProto, .referenceErrorProto, .suppressedErrorProto,
  .syntaxErrorProto, .typeErrorProto, .uriErrorProto, .objectToString,
  .arrayValues, .mapProto, .setProto, .iteratorProto,
  .objectProto, .asyncFunctionProto, .functionProto, .booleanProto,
  .dateProto, .regExpProto, .numberProto, .stringProto,
  .bigintProto, .symbolProto, .arrayProto, .escape,
  .unescape]

def Extra.get (r : Realm) : Extra → ObjectId
  | .generatorNext => r.generatorNext
  | .asyncGeneratorFunctionProto => r.generatorFunctionProto true
  | .generatorFunctionProto => r.generatorFunctionProto false
  | .promiseProto => r.promiseProto
  | .finalizationRegistryProto => r.weakProto .registry
  | .weakMapProto => r.weakProto .map
  | .weakRefProto => r.weakProto .ref
  | .weakSetProto => r.weakProto .set
  | .asyncDisposableStackProto => r.disposableProto true
  | .disposableStackProto => r.disposableProto false
  | .arrayBufferProto => r.arrayBufferProto
  | .sharedArrayBufferProto => r.sharedArrayBufferProto
  | .typedArrayProto => r.typedArrayProto
  | .bigInt64ArrayProto => r.typedProto .i64
  | .bigUint64ArrayProto => r.typedProto .u64
  | .float16ArrayProto => r.typedProto (.float .binary16)
  | .float32ArrayProto => r.typedProto (.float .binary32)
  | .float64ArrayProto => r.typedProto (.float .binary64)
  | .int8ArrayProto => r.typedProto .i8
  | .int16ArrayProto => r.typedProto .i16
  | .int32ArrayProto => r.typedProto .i32
  | .uint8ArrayProto => r.typedProto .u8
  | .uint8ClampedArrayProto => r.typedProto .clamped
  | .uint16ArrayProto => r.typedProto .u16
  | .uint32ArrayProto => r.typedProto .u32
  | .dataViewProto => r.dataViewProto
  | .aggregateErrorProto => r.errorProto .aggregate
  | .errorProto => r.errorProto .base
  | .evalErrorProto => r.errorProto .eval
  | .rangeErrorProto => r.errorProto (.native .rangeError)
  | .referenceErrorProto => r.errorProto (.native .referenceError)
  | .suppressedErrorProto => r.errorProto .suppressed
  | .syntaxErrorProto => r.errorProto (.native .syntaxError)
  | .typeErrorProto => r.errorProto (.native .typeError)
  | .uriErrorProto => r.errorProto (.native .uriError)
  | .objectToString => r.objectToString
  | .arrayValues => r.arrayValues
  | .mapProto => r.mapProto
  | .setProto => r.setProto
  | .iteratorProto => r.iteratorProto
  | .objectProto => r.objectProto
  | .asyncFunctionProto => r.asyncFunctionProto
  | .functionProto => r.functionProto
  | .booleanProto => r.booleanProto
  | .dateProto => r.dateProto
  | .regExpProto => r.regExpProto
  | .numberProto => r.numberProto
  | .stringProto => r.stringProto
  | .bigintProto => r.bigintProto
  | .symbolProto => r.symbolProto
  | .arrayProto => r.arrayProto
  | .escape => r.globalFunction .escape
  | .unescape => r.globalFunction .unescape

inductive Slot where
  | global
  | intrinsic (i : Intrinsic)
  | extra (e : Extra)
  deriving DecidableEq

def slots := Slot.global :: (Intrinsic.all.map Slot.intrinsic ++ extras.map Slot.extra)

def Slot.get (r : Realm) : Slot → ObjectId
  | .global => r.globalObject
  | .intrinsic i => i.get r
  | .extra e => e.get r

def Slot.offset : Slot → Nat
  | .global => 0
  | .intrinsic i => i.ctorIdx + 1
  | .extra e => e.ctorIdx + 76

/-- Relative object addresses are 0 for the global, 1 to 75 for the
intrinsics in table order and 76 to 128 for other named objects. The
realm and environment use separate address spaces. Symbol addresses
are shared in the agent's symbol space regardless of realm base. -/
def realm (p : Policies) (base : Nat := 0) : Realm where
  identity := base
  globalEnv := ⟨base⟩
  hostDefined := p.hostDefined
  agentSignifier := p.agentSignifier
  browser := p.browser
  options := {web := p.web,roundUp := p.roundUp,toPrimitiveSymbol := ⟨12⟩}
  parseIntPolicy := p.parseIntPolicy
  localeStringPolicy := p.localeStringPolicy
  localeFormatPolicy := p.localeFormatPolicy
  localizedListSeparator := p.localizedListSeparator
  timeZone := p.timeZone
  timeZoneName := p.timeZoneName
  dateFallback := p.dateFallback
  mathPolicy := p.mathPolicy
  power := p.power
  asyncDisposeSymbol := ⟨0⟩
  asyncIteratorSymbol := ⟨1⟩
  disposeSymbol := ⟨2⟩
  hasInstanceSymbol := ⟨3⟩
  isConcatSpreadableSymbol := ⟨4⟩
  iteratorSymbol := ⟨5⟩
  matchSymbol := ⟨6⟩
  matchAllSymbol := ⟨7⟩
  replaceSymbol := ⟨8⟩
  searchSymbol := ⟨9⟩
  speciesSymbol := ⟨10⟩
  splitSymbol := ⟨11⟩
  tagSymbol := ⟨13⟩
  unscopablesSymbol := ⟨14⟩
  generatorNext := ⟨base + 76⟩
  generatorFunctionProto := fun
    | true => ⟨base + 77⟩
    | false => ⟨base + 78⟩
  generatorFunctionConstructor := fun
    | true => ⟨base + 8⟩
    | false => ⟨base + 32⟩
  generatorProto := fun
    | true => ⟨base + 9⟩
    | false => ⟨base + 33⟩
  promiseConstructor := ⟨base + 49⟩
  promiseProto := ⟨base + 79⟩
  asyncIteratorProto := ⟨base + 10⟩
  asyncFromSyncIteratorProto := ⟨base + 6⟩
  weakConstructor := fun
    | .registry => ⟨base + 26⟩
    | .map => ⟨base + 72⟩
    | .ref => ⟨base + 73⟩
    | .set => ⟨base + 74⟩
  weakProto := fun
    | .registry => ⟨base + 80⟩
    | .map => ⟨base + 81⟩
    | .ref => ⟨base + 82⟩
    | .set => ⟨base + 83⟩
  disposableConstructor := fun
    | true => ⟨base + 5⟩
    | false => ⟨base + 20⟩
  disposableProto := fun
    | true => ⟨base + 84⟩
    | false => ⟨base + 85⟩
  iteratorConstructor := ⟨base + 39⟩
  wrapForValidIteratorProto := ⟨base + 75⟩
  iteratorHelperProto := ⟨base + 40⟩
  arrayBufferConstructor := ⟨base + 3⟩
  arrayBufferProto := ⟨base + 86⟩
  sharedArrayBufferConstructor := ⟨base + 58⟩
  sharedArrayBufferProto := ⟨base + 87⟩
  typedArrayConstructor := ⟨base + 65⟩
  typedArrayProto := ⟨base + 88⟩
  typedConstructor := fun
    | .i64 => ⟨base + 13⟩
    | .u64 => ⟨base + 14⟩
    | (.float .binary16) => ⟨base + 27⟩
    | (.float .binary32) => ⟨base + 28⟩
    | (.float .binary64) => ⟨base + 29⟩
    | .i8 => ⟨base + 34⟩
    | .i16 => ⟨base + 35⟩
    | .i32 => ⟨base + 36⟩
    | .u8 => ⟨base + 67⟩
    | .clamped => ⟨base + 68⟩
    | .u16 => ⟨base + 69⟩
    | .u32 => ⟨base + 70⟩
  typedProto := fun
    | .i64 => ⟨base + 89⟩
    | .u64 => ⟨base + 90⟩
    | (.float .binary16) => ⟨base + 91⟩
    | (.float .binary32) => ⟨base + 92⟩
    | (.float .binary64) => ⟨base + 93⟩
    | .i8 => ⟨base + 94⟩
    | .i16 => ⟨base + 95⟩
    | .i32 => ⟨base + 96⟩
    | .u8 => ⟨base + 97⟩
    | .clamped => ⟨base + 98⟩
    | .u16 => ⟨base + 99⟩
    | .u32 => ⟨base + 100⟩
  dataViewConstructor := ⟨base + 16⟩
  dataViewProto := ⟨base + 101⟩
  atomicsObject := ⟨base + 11⟩
  errorConstructor := fun
    | .aggregate => ⟨base + 1⟩
    | .base => ⟨base + 23⟩
    | .eval => ⟨base + 25⟩
    | (.native .rangeError) => ⟨base + 51⟩
    | (.native .referenceError) => ⟨base + 52⟩
    | .suppressed => ⟨base + 61⟩
    | (.native .syntaxError) => ⟨base + 63⟩
    | (.native .typeError) => ⟨base + 66⟩
    | (.native .uriError) => ⟨base + 71⟩
  errorProto := fun
    | .aggregate => ⟨base + 102⟩
    | .base => ⟨base + 103⟩
    | .eval => ⟨base + 104⟩
    | (.native .rangeError) => ⟨base + 105⟩
    | (.native .referenceError) => ⟨base + 106⟩
    | .suppressed => ⟨base + 107⟩
    | (.native .syntaxError) => ⟨base + 108⟩
    | (.native .typeError) => ⟨base + 109⟩
    | (.native .uriError) => ⟨base + 110⟩
  objectConstructor := ⟨base + 46⟩
  objectToString := ⟨base + 111⟩
  globalFunction := fun
    | .decodeURI => ⟨base + 18⟩
    | .decodeURIComponent => ⟨base + 19⟩
    | .encodeURI => ⟨base + 21⟩
    | .encodeURIComponent => ⟨base + 22⟩
    | .isFinite => ⟨base + 37⟩
    | .isNaN => ⟨base + 38⟩
    | .parseFloat => ⟨base + 47⟩
    | .parseInt => ⟨base + 48⟩
    | .escape => ⟨base + 127⟩
    | .unescape => ⟨base + 128⟩
  proxyConstructor := ⟨base + 50⟩
  reflectObject := ⟨base + 53⟩
  throwTypeError := ⟨base + 64⟩
  arrayConstructor := ⟨base + 2⟩
  arrayValues := ⟨base + 112⟩
  arrayIteratorProto := ⟨base + 4⟩
  stringConstructor := ⟨base + 59⟩
  stringIteratorProto := ⟨base + 60⟩
  jsonObject := ⟨base + 41⟩
  mapConstructor := ⟨base + 42⟩
  setConstructor := ⟨base + 56⟩
  mapProto := ⟨base + 113⟩
  setProto := ⟨base + 114⟩
  iteratorProto := ⟨base + 115⟩
  forInIteratorProto := ⟨base + 30⟩
  mapIteratorProto := ⟨base + 43⟩
  setIteratorProto := ⟨base + 57⟩
  objectProto := ⟨base + 116⟩
  asyncFunctionConstructor := ⟨base + 7⟩
  asyncFunctionProto := ⟨base + 117⟩
  functionConstructor := ⟨base + 31⟩
  evalFunction := ⟨base + 24⟩
  functionProto := ⟨base + 118⟩
  booleanProto := ⟨base + 119⟩
  dateConstructor := ⟨base + 17⟩
  dateProto := ⟨base + 120⟩
  mathObject := ⟨base + 44⟩
  numberConstructor := ⟨base + 45⟩
  booleanConstructor := ⟨base + 15⟩
  bigintConstructor := ⟨base + 12⟩
  symbolConstructor := ⟨base + 62⟩
  regExpConstructor := ⟨base + 54⟩
  regExpProto := ⟨base + 121⟩
  regExpStringIteratorProto := ⟨base + 55⟩
  numberProto := ⟨base + 122⟩
  stringProto := ⟨base + 123⟩
  bigintProto := ⟨base + 124⟩
  symbolProto := ⟨base + 125⟩
  arrayProto := ⟨base + 126⟩
  globalObject := ⟨base⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Kernel check of the layout against the fields used by Intrinsic.get
and every additional address. This checks each projection on the actual
Realm value rather than just counting the constructors of two enums. -/
theorem address (p : Policies) (base : Nat) (s : Slot) :
    s.get (realm p base) = ⟨base + s.offset⟩ := by
  cases s with
  | global => rfl
  | intrinsic i => cases i <;> rfl
  | extra e => cases e <;> rfl

theorem slots_length : slots.length = 129 := rfl

theorem lookup_offset (s : Slot) : slots[s.offset]? = some s := by
  cases s with
  | global => rfl
  | intrinsic i => cases i <;> rfl
  | extra e => cases e <;> rfl

theorem offset_lt (s : Slot) : s.offset < 129 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (lookup_offset s)
  exact slots_length ▸ lt

theorem assigned (p : Policies) (base : Nat) (s : Slot) :
    base ≤ (s.get (realm p base)).id ∧ (s.get (realm p base)).id < base + 129 := by
  rw [address]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (offset_lt s) base⟩

theorem slot_injective (p : Policies) (base : Nat) {a b : Slot}
    (same : a.get (realm p base) = b.get (realm p base)) : a = b := by
  rw [address,address] at same
  have offset := Nat.add_left_cancel (ObjectId.mk.inj same)
  exact Option.some.inj ((lookup_offset a).symm.trans (offset ▸ lookup_offset b))

theorem intrinsic_injective (p : Policies) (base : Nat) (i j : Intrinsic)
    (same : i.get (realm p base) = j.get (realm p base)) : i = j :=
  Slot.intrinsic.inj (slot_injective p base (a := .intrinsic i) (b := .intrinsic j) same)

theorem intrinsic_address (p : Policies) (base : Nat) (i : Intrinsic) :
    (i.get (realm p base)).id = base + (i.ctorIdx + 1) :=
  congrArg ObjectId.id (address p base (.intrinsic i))

theorem intrinsic_bound (p : Policies) (base : Nat) (i : Intrinsic) :
    base < (i.get (realm p base)).id ∧ (i.get (realm p base)).id ≤ base + 75 := by
  rw [intrinsic_address]
  have upper : i.ctorIdx < 75 := by cases i <;> decide
  omega

theorem wellFormed (p : Policies) (base : Nat) (h : Heap)
    (present : ∀ i : Intrinsic, (h.objects (i.get (realm p base))).isSome = true) :
    Intrinsic.WellFormed (realm p base) h :=
  ⟨intrinsic_injective p base,present⟩

theorem separate (p q : Policies) {a b : Nat} (disjoint : a + 129 ≤ b) (x y : Slot) :
    x.get (realm p a) ≠ y.get (realm q b) := by
  intro eq
  have lo := (assigned q b y).1
  have hi := (assigned p a x).2
  rw [eq] at hi
  omega

theorem unnamed_fresh (p : Policies) (base : Nat) (s : Slot) (o : ObjectId)
    (high : base + 1000 ≤ o.id) : s.get (realm p base) ≠ o := by
  intro eq
  have hi := (assigned p base s).2
  rw [eq] at hi
  omega

theorem shared_symbols (p q : Policies) (a b : Nat) :
    wellKnownSymbols (realm p a) = wellKnownSymbols (realm q b) := rfl

theorem symbol_ids (p : Policies) (base : Nat) :
    (wellKnownSymbols (realm p base)).map (fun (_,s,_) => s.id) = List.range 15 := rfl

theorem all_addresses (p : Policies) (base : Nat) :
    slots.map (Slot.get (realm p base)) =
      (List.range 129).map (fun i => ObjectId.mk (base + i)) := rfl

theorem nodup_addresses (p : Policies) (base : Nat) :
    (slots.map (Slot.get (realm p base))).Nodup := by
  rw [all_addresses,List.Nodup,List.pairwise_map]
  exact List.nodup_range.imp fun ne eq => ne (Nat.add_left_cancel (ObjectId.mk.inj eq))

theorem member_iff (p : Policies) (base : Nat) (o : ObjectId) :
    o ∈ slots.map (Slot.get (realm p base)) ↔ base ≤ o.id ∧ o.id < base + 129 := by
  rw [all_addresses,List.mem_map]
  constructor
  · rintro ⟨n,inRange,rfl⟩
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (List.mem_range.mp inRange) _⟩
  · rintro ⟨lower,upper⟩
    refine ⟨o.id - base,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le lower]

/-- Enough for an initializer that checks every address in the table
interval, without branching on the intrinsic symbols in the proof. -/
theorem wellFormed_interval (p : Policies) (base : Nat) (h : Heap)
    (present : ∀ n, base < n → n ≤ base + 75 → (h.objects ⟨n⟩).isSome = true) :
    Intrinsic.WellFormed (realm p base) h := by
  apply wellFormed
  intro i
  obtain ⟨lo,hi⟩ := intrinsic_bound p base i
  exact present _ lo hi

end Ecma262.Runtime.RealmLayout
