module

public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.FunctionExecution
public import Ecma262.Runtime.Laws

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpInstances

set_option maxRecDepth 4096
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {o ctor proto : ObjectId} {r : Realm}
  {c : Cell} {pattern flags old : Value} {src mods : JSString} {tree : Grammar.Node}
  {err : Abrupt}

/-- Only ordinary internal methods are used after prototype selection.
The selected prototype may itself be exotic. -/
def OrdinaryMethods (δ : Dispatch) : Prop :=
  ∀ {α} (stack : ContextStack) (o : ObjectId) (c : Cell) (m : Method α),
    c.flavor = .ordinary → c.typedArray = none →
    δ.body stack o c m = ordinaryBody o c m

theorem ecma (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) : OrdinaryMethods (ecmaDispatch initial opts host policy) := by
  intro α stack obj cell m flavor typed
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,typed]

def indexKey := key "lastIndex"
def index (value : Value) (writable : Bool) : Property := ⟨.data value writable,false,false⟩
def blank (proto : ObjectId) := ordinaryWithSlots (some proto) patternSlots
def allocated (proto : ObjectId) : Cell :=
  {blank proto with base := (blank proto).base.put indexKey (index .undefined true)}

theorem allocated_shape (p : ObjectId) :
    (allocated p).base.prototype = some p ∧
    (allocated p).base.extensible = true ∧
    (allocated p).flavor = .ordinary ∧
    (allocated p).undefinedSlots = ["OriginalSource","OriginalFlags","RegExpRecord","RegExpMatcher"] ∧
    (allocated p).regExp = none ∧ (allocated p).regExpMatcher = true ∧
    (allocated p).base.order = [indexKey] ∧
    (allocated p).base.own indexKey = some (index .undefined true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def afterAlloc (h : Heap) (o proto : ObjectId) :=
  (h.set o (blank proto)).set o (allocated proto)

theorem allocate (ordinary : OrdinaryMethods δ)
    (selected : Runs δ h (getPrototypeFromConstructor r ctor Realm.regExpProto) h₁ (.ok proto))
    (fresh : h₁.objects o = none) :
    Runs δ h (regExpAlloc r ctor) (afterAlloc h₁ o proto) (.ok o) := by
  unfold regExpAlloc ordinaryCreateFromConstructor
  refine Runs.bind_normal (Runs.bind_normal selected (.step (.alloc fresh) .done)) ?_
  have own := Ecma262.Runtime.Heap.get_set h₁ o (blank proto)
  have method := ordinary h₁.contexts o (blank proto)
    (.defineOwn indexKey ⟨.data none (some true),some false,some false⟩) rfl rfl
  exact .step (.invoke own method (.step (.write own) .done)) .done

theorem allocation_error
    (failed : Runs δ h (getPrototypeFromConstructor r ctor Realm.regExpProto) h₁ (.error err)) :
    Runs δ h (regExpAlloc r ctor) h₁ (.error err) :=
  Runs.bind_abrupt (Runs.bind_abrupt failed)

def install (c : Cell) (r : Realm) (src mods : JSString) (tree : Grammar.Node) : Cell :=
  {c.initializeSlots patternSlots with regExp := some ⟨src,mods,tree,r.browser⟩}

def reset (c : Cell) : Cell :=
  {c with base := c.base.put indexKey (index (.number .zero) true)}

theorem reset_shape (p : ObjectId) (r : Realm) (src mods : JSString) (tree : Grammar.Node) :
    let c := reset (install (allocated p) r src mods tree)
    c.base.prototype = some p ∧ c.base.extensible = true ∧ c.flavor = .ordinary ∧
    c.undefinedSlots = [] ∧ c.regExp = some ⟨src,mods,tree,r.browser⟩ ∧
    c.base.order = [indexKey] ∧ c.base.own indexKey = some (index (.number .zero) true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem read_index (ordinary : OrdinaryMethods δ) (flavor : c.flavor = .ordinary)
    (typed : c.typedArray = none) (found : h.objects o = some c)
    {w : Bool} (own : c.base.own indexKey = some (index old w)) :
    Executes δ h (.invoke o (.own indexKey)) h (.ok (some (index old w))) := by
  rw [← own]
  exact .invoke found (ordinary _ _ _ _ flavor typed) .done

theorem reset_success (ordinary : OrdinaryMethods δ) (flavor : c.flavor = .ordinary)
    (typed : c.typedArray = none) (found : h.objects o = some c)
    (own : c.base.own indexKey = some (index old true)) :
    Runs δ h (setLastIndex o 0) (h.set o (reset c)) (.ok ()) := by
  have read := read_index ordinary flavor typed found own
  have update := ordinary h.contexts o c
    (.defineOwn indexKey {fields := .data (some (.number .zero)) none}) flavor typed
  change _ = some (saveChange o c (c.base.defineOwnProperty indexKey _)) at update
  rw [Ordinary.defineOwnProperty,own] at update
  have define : Executes δ h (.invoke o
      (.defineOwn indexKey {fields := .data (some (.number .zero)) none}))
      (h.set o (reset c)) (.ok true) :=
    .invoke found update (.step (.write found) .done)
  have method := ordinary h.contexts o c (.set indexKey (.number .zero) (.object o)) flavor typed
  exact .step (.invoke found method (.step read (.step read (.step define .done)))) .done

theorem reset_failure (ordinary : OrdinaryMethods δ) (flavor : c.flavor = .ordinary)
    (typed : c.typedArray = none) (found : h.objects o = some c)
    (own : c.base.own indexKey = some (index old false)) :
    Runs δ h (setLastIndex o 0) h (.error (.fault .typeError)) := by
  have read := read_index ordinary flavor typed found own
  have method := ordinary h.contexts o c (.set indexKey (.number .zero) (.object o)) flavor typed
  exact .step (.invoke found method (.step read .done)) .done

def Parsed (r : Realm) (src mods : JSString) (result : Option Grammar.Node) : Prop :=
  RegExp.ParsePattern r.browser
    (RegExp.text src (RegExp.hasEitherUnicodeFlag (RegExp.modeOf mods)))
    (mods.val.contains 117) (mods.val.contains 118) result

theorem source_error (first : Runs δ h (patternString r pattern) h₁ (.error err)) :
    Runs δ h (regExpInitialize r o pattern flags) h₁ (.error err) :=
  Runs.bind_abrupt first

theorem flags_error (first : Runs δ h (patternString r pattern) h₁ (.ok src))
    (second : Runs δ h₁ (patternString r flags) h₂ (.error err)) :
    Runs δ h (regExpInitialize r o pattern flags) h₂ (.error err) :=
  Runs.bind_normal first (Runs.bind_abrupt second)

theorem invalid_flags (first : Runs δ h (patternString r pattern) h₁ (.ok src))
    (second : Runs δ h₁ (patternString r flags) h₂ (.ok mods))
    (invalid : RegExp.validFlags mods = false) :
    Runs δ h (regExpInitialize r o pattern flags) h₂ (.error (.fault .syntaxError)) := by
  refine Runs.bind_normal first (Runs.bind_normal second ?_)
  simp only [invalid]
  exact .done

theorem invalid_pattern (first : Runs δ h (patternString r pattern) h₁ (.ok src))
    (second : Runs δ h₁ (patternString r flags) h₂ (.ok mods))
    (valid : RegExp.validFlags mods = true) (invalid : Parsed r src mods none) :
    Runs δ h (regExpInitialize r o pattern flags) h₂ (.error (.fault .syntaxError)) := by
  refine Runs.bind_normal first (Runs.bind_normal second ?_)
  simp only [valid]
  exact .step (.parsePattern invalid) .done

theorem incompatible (r : Realm) (src mods : JSString)
    (u : mods.val.contains 117 = true) (v : mods.val.contains 118 = true) :
    Parsed r src mods none := by
  rintro ⟨tree,success⟩
  rw [RegExp.PatternGrammar.success, u, v] at success
  exact success

/-- The heap used for the slot write is the one *after* both conversions.
Its lastIndex may have been frozen by user code in either conversion. -/
def afterInit (h : Heap) (o : ObjectId) (c : Cell) (writable : Bool) :=
  let installed := h.set o c
  if writable then installed.set o (reset c) else installed

def initOutcome (o : ObjectId) (writable : Bool) : Outcome ObjectId :=
  if writable then .ok o else .error (.fault .typeError)

theorem initialize_run {writable : Bool}
    (ordinary : OrdinaryMethods δ) (first : Runs δ h (patternString r pattern) h₁ (.ok src))
    (second : Runs δ h₁ (patternString r flags) h₂ (.ok mods))
    (valid : RegExp.validFlags mods = true) (parsed : Parsed r src mods (some tree))
    (found : h₂.objects o = some c) (flavor : c.flavor = .ordinary) (typed : c.typedArray = none)
    (own : c.base.own indexKey = some (index old writable)) :
    Runs δ h (regExpInitialize r o pattern flags)
      (afterInit h₂ o (install c r src mods tree) writable) (initOutcome o writable) := by
  refine Runs.bind_normal first (Runs.bind_normal second ?_)
  simp only [valid]
  refine .step (.parsePattern parsed) (.step (.read found) (.step (.write found) ?_))
  have newCell := Ecma262.Runtime.Heap.get_set h₂ o (install c r src mods tree)
  change Runs δ (h₂.set o (install c r src mods tree)) (do setLastIndex o 0; pure o) _ _
  cases writable with
  | true => exact Runs.bind_normal (reset_success (c := install c r src mods tree) ordinary flavor typed newCell own) .done
  | false => exact Runs.bind_abrupt (reset_failure (c := install c r src mods tree) ordinary flavor typed newCell own)

/-- RegExpCreate from strings, including the prototype selection, actual
allocation, descriptor creation, parsing, installation and strict Set. -/
theorem create
    (ordinary : OrdinaryMethods δ)
    (selected : Runs δ h (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto)
      h₁ (.ok proto))
    (fresh : h₁.objects o = none) (valid : RegExp.validFlags mods = true)
    (parsed : Parsed r src mods (some tree)) :
    Runs δ h (regExpCreate r (.string src) (.string mods))
      (afterInit (afterAlloc h₁ o proto) o (install (allocated proto) r src mods tree) true)
      (.ok o) := by
  refine Runs.bind_normal (allocate ordinary selected fresh) ?_
  exact initialize_run (writable := true) (old := .undefined) ordinary .done .done valid parsed
    (Ecma262.Runtime.Heap.get_set _ _ (allocated proto)) rfl rfl rfl

/-- A failed strict Set on an existing non-writable lastIndex does not
undo the preceding slot writes, even if the old lastIndex was already +0. -/
theorem compile_frozen
    (ordinary : OrdinaryMethods δ) (found : h.objects o = some c)
    (brand : c.regExpMatcher = true) (flavor : c.flavor = .ordinary) (typed : c.typedArray = none)
    (own : c.base.own indexKey = some (index old false))
    (valid : RegExp.validFlags mods = true) (parsed : Parsed r src mods (some tree)) :
    Runs δ h (regExpCompile r (.object o) (.string src) (.string mods))
      (h.set o (install c r src mods tree)) (.error (.fault .typeError)) := by
  have recv : Runs δ h (requireRegExp (.object o)) h (.ok o) := by
    refine .step (.read found) ?_
    change Runs δ h (if c.regExpMatcher then .done o else .raise .typeError) _ _
    rw [brand]
    exact .done
  have init : Runs δ h (regExpInitialize r o (.string src) (.string mods))
      (h.set o (install c r src mods tree)) (.error (.fault .typeError)) :=
    initialize_run ordinary .done .done valid parsed found flavor typed own
  exact Runs.bind_normal recv (Runs.bind_normal (.done (result := .ok (Value.string src,Value.string mods))) (Runs.bind_abrupt init))


section Order
variable {active input fn : ObjectId} {isPattern legacy : Bool} {v actual : Value}
  {slot : RegExp.Slots} {out : Outcome ObjectId}

/-- A specification question-mark step either returns the exact error
and final heap, or evaluates the remaining steps in the new heap. -/
def Then (δ : Dispatch) (h : Heap) (p : Program α) (endHeap : Heap) (out : Outcome β)
    (next : Heap → α → Prop) : Prop :=
  (∃ mid value, Runs δ h p mid (.ok value) ∧ next mid value) ∨
  (∃ e, Runs δ h p endHeap (.error e) ∧ out = .error e)

private theorem sequenced {p : Program α} {k : α → Program β} {result : Outcome β}
    {next : Heap → α → Prop} (tail : ∀ h₁ x, Runs δ h₁ (k x) h₃ result ↔ next h₁ x) :
    Runs δ h (Program.bind p k) h₃ result ↔ Then δ h p h₃ result next := by
  rw [Conventions.question_iff]
  simp only [Then,tail]

/-- All possible executions of new RegExp, including abrupt completions.
In particular, argument getters precede prototype lookup, which precedes
both ToString conversions. The constructor identity shortcut is absent. -/
theorem construct_iff :
    Runs δ h (regExpConstructor r active (some ctor) pattern flags) h₃ out ↔
      Then δ h (isRegExp r pattern) h₃ out fun h₀ branded =>
      Then δ h₀ (regExpArguments pattern flags branded false) h₃ out fun h₁ args =>
      Then δ h₁ (regExpAlloc r ctor) h₃ out fun h₂ obj =>
        Runs δ h₂ (regExpInitialize r obj args.1 args.2) h₃ out := by
  refine sequenced fun h₀ branded => ?_
  change Runs δ h₀ (do
    let (p,f) ← regExpArguments pattern flags branded false
    let o ← regExpAlloc r ctor
    regExpInitialize r o p f) h₃ out ↔ _
  refine sequenced fun h₁ args => ?_
  cases args
  exact sequenced fun _ _ => Iff.rfl

theorem matcher_throws (target : Option ObjectId)
    (thrown : Executes δ h (.invoke input (.get (.sym r.matchSymbol) (.object input))) h₁ (.error err)) :
    Runs δ h (regExpConstructor r active target (.object input) flags) h₁ (.error err) :=
  .step thrown .done

theorem identity_call
    (matcher : Executes δ h (.invoke input (.get (.sym r.matchSymbol) (.object input))) h₁
      (.ok (.boolean true)))
    (same : Executes δ h₁ (.invoke input (.get (key "constructor") (.object input))) h₂
      (.ok (.object active))) :
    Runs δ h (regExpConstructor r active none (.object input) .undefined) h₂ (.ok input) := by
  refine .step matcher (.step same ?_)
  simp only [Program.bind,beq_self_eq_true,ite_true]
  exact .done

theorem constructor_throws
    (matcher : Executes δ h (.invoke input (.get (.sym r.matchSymbol) (.object input))) h₁
      (.ok (.boolean true)))
    (thrown : Executes δ h₁ (.invoke input (.get (key "constructor") (.object input))) h₂
      (.error err)) :
    Runs δ h (regExpConstructor r active none (.object input) .undefined) h₂ (.error err) :=
  .step matcher (.step thrown .done)

theorem copy_original (found : h.objects input = some c) (slots : c.regExp = some slot) :
    Runs δ h (regExpArguments (.object input) .undefined isPattern legacy) h
      (.ok (.string slot.source,.string slot.flags)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,Cell.regExpMatcher,slots]
  cases legacy <;> exact .done

theorem legacy_rejects_flags (found : h.objects input = some c)
    (brand : c.regExpMatcher = true) (provided : flags ≠ .undefined) :
    Runs δ h (regExpArguments (.object input) flags false true) h
      (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,brand,ite_true,Bool.and_eq_true,bne_iff_ne]
  rw [ite_eq_left ⟨trivial,provided⟩]
  exact .done

theorem unbranded_getters (found : h.objects input = some c) (brand : c.regExpMatcher = false)
    (source : Executes δ h (.invoke input (.get (key "source") (.object input))) h₁ (.ok v))
    (modifiers : Executes δ h₁ (.invoke input (.get (key "flags") (.object input))) h₂ (.ok actual)) :
    Runs δ h (regExpArguments (.object input) .undefined true false) h₂ (.ok (v,actual)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,brand]
  exact .step source (.step modifiers .done)

theorem explicit_flags (found : h.objects input = some c) (brand : c.regExpMatcher = false)
    (provided : flags ≠ .undefined)
    (source : Executes δ h (.invoke input (.get (key "source") (.object input))) h₁ (.ok v)) :
    Runs δ h (regExpArguments (.object input) flags true false) h₁ (.ok (v,flags)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,brand,beq_iff_eq,provided]
  exact .step source .done


theorem coercion_throws
    (getter : Executes δ h (.invoke input (.get (.sym r.options.toPrimitiveSymbol) (.object input)))
      h₁ (.ok (.object fn)))
    (found : h₁.objects fn = some c) (callable : c.callable = true)
    (thrown : Executes δ h₁ (.invoke fn (.call (.object input) [.string Hint.string.text]))
      h₂ (.error err)) :
    Runs δ h (patternString r (.object input)) h₂ (.error err) := by
  refine .step getter (.step (.read found) ?_)
  simp only [Program.bind,callable]
  exact .step thrown .done

theorem coercion_returns
    (getter : Executes δ h (.invoke input (.get (.sym r.options.toPrimitiveSymbol) (.object input)))
      h₁ (.ok (.object fn)))
    (found : h₁.objects fn = some c) (callable : c.callable = true)
    (called : Executes δ h₁ (.invoke fn (.call (.object input) [.string Hint.string.text]))
      h₂ (.ok (.string src))) :
    Runs δ h (patternString r (.object input)) h₂ (.ok src) := by
  refine .step getter (.step (.read found) ?_)
  simp only [Program.bind,callable]
  exact .step called .done


/-- Both inputs are converted exactly in order. Replacing each converted
result by the String value leaves the rest of the algorithm unchanged. -/
theorem conversions_iff :
    Runs δ h (regExpInitialize r o pattern flags) h₃ out ↔
      Then δ h (patternString r pattern) h₃ out fun h₁ source =>
      Then δ h₁ (patternString r flags) h₃ out fun h₂ modifiers =>
        Runs δ h₂ (regExpInitialize r o (.string source) (.string modifiers)) h₃ out := by
  exact sequenced fun _ _ => sequenced fun _ _ => Iff.rfl

theorem compile_iff {recv : Value} {result : Outcome Value} :
    Runs δ h (regExpCompile r recv pattern flags) h₃ result ↔
      Then δ h (requireRegExp recv) h₃ result fun h₀ obj =>
      Then δ h₀ (regExpArguments pattern flags false true) h₃ result fun h₁ args =>
      Then δ h₁ (regExpInitialize r obj args.1 args.2) h₃ result fun h₂ value =>
        h₂ = h₃ ∧ result = .ok (.object value) := by
  refine sequenced fun h₀ obj => sequenced fun h₁ args => ?_
  cases args
  refine sequenced fun h₂ value => ?_
  constructor
  · intro run
    cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .done

theorem brand_iff (c : Cell) : c.regExpMatcher = c.hasInternalSlot .RegExpMatcher := by
  simp [Cell.hasInternalSlot,Cell.typedSlot,Cell.regExpMatcher,RequiredSlot.name]

theorem allocated_is_regexp
    (matcher : Executes δ h (.invoke input (.get (.sym r.matchSymbol) (.object input))) h₁
      (.ok .undefined))
    (found : h₁.objects input = some (allocated proto)) :
    Runs δ h (isRegExp r (.object input)) h₁ (.ok true) :=
  .step matcher (.step (.read found) .done)

theorem allocated_arguments (found : h.objects input = some (allocated proto))
    (isPattern legacy : Bool) :
    Runs δ h (regExpArguments (.object input) .undefined isPattern legacy)
      h (.ok (.undefined,.undefined)) := by
  cases legacy <;> exact .step (.read found) .done


end Order

theorem valid_flags_iff (mods : JSString) :
    RegExp.validFlags mods = true ↔
      mods.val.Nodup ∧ ∀ u ∈ mods.val, u ∈ ([100,103,105,109,115,117,118,121] : Units) := by
  simp [RegExp.validFlags]

theorem pattern_text (src mods : JSString) :
    RegExp.text src (RegExp.hasEitherUnicodeFlag (RegExp.modeOf mods)) =
      if mods.val.contains 117 || mods.val.contains 118
      then UTF16.stringToCodePoints src else src.val.map UTF16.single := by
  unfold RegExp.modeOf
  cases mods.val.contains 117 <;> cases mods.val.contains 118 <;> rfl

end Ecma262.Runtime.RegExpInstances
