module

public import Ecma262.Runtime.ObjectGrouping.Output

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping.Entries
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardObjects (initialized builtFunction metadata)
open TemplateAudit (Exact)
open CollectionAbrupt (expose_error)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h final : Heap} {c : Cell}
    {items raw value recv : Value} {target fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

abbrev Adder (r : Realm) (h : Heap) (fn target : ObjectId) :=
  Entry r h fn (.fromEntriesAdder target) JSString.empty 2 false

def fresh (r : Realm) (target : ObjectId) :=
  builtinCell r (.fromEntriesAdder target) (some r.functionProto)

def sized (r : Realm) (target : ObjectId) : Cell :=
  let c := fresh r target
  {c with base := c.base.put lengthKey (metadata (.number (.ofInt 2)))}

def named (r : Realm) (target : ObjectId) : Cell :=
  {sized r target with initialName := some JSString.empty}

def complete (r : Realm) (target : ObjectId) :=
  builtFunction r (.fromEntriesAdder target) r.functionProto 2 JSString.empty JSString.empty

def prepared (r : Realm) (h : Heap) (target fn : ObjectId) :=
  initialized h r fn (.fromEntriesAdder target) r.functionProto 2 JSString.empty JSString.empty

theorem adder (r : Realm) (h : Heap) (target fn : ObjectId) :
    Adder r (prepared r h target fn) fn target :=
  ⟨complete r target,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem other (ne : obj ≠ fn) : (prepared r h target fn).objects obj = h.objects obj := by
  simp only [prepared,initialized,Heap.get_other _ _ _ _ ne]

private theorem length (live : h.objects fn = some (fresh r target)) :
    Exact dispatch h (setFunctionLength fn (.ofInt 2)) (h.set fn (sized r target)) () := by
  apply Exact.define
  intro last out
  rw [StringInstances.invoke_iff (p := saveChange fn (fresh r target)
    (true,(sized r target).base)) live rfl,ArrayInstances.save_iff live]
  rfl

private theorem name (live : h.objects fn = some (sized r target)) :
    Exact dispatch h (setFunctionName fn (.inl (.str JSString.empty)))
      ((h.set fn (named r target)).set fn (complete r target)) () := by
  let d : Descriptor := ⟨.data (some (.string JSString.empty)) (some false),some false,some true⟩
  intro last out
  simp only [setFunctionName,functionName,Bind.bind,pure,Program.bind,Program.done]
  rw [CollectionKeys.Methods.read_at live]
  change Runs _ _ (Program.bind (write fn (named r target)) fun _ =>
    definePropertyOrThrow fn (key "name") d) _ _ ↔ _
  rw [CollectionKeys.Methods.write_at live]
  have step : Exact dispatch (h.set fn (named r target)) (definePropertyOrThrow fn (key "name") d)
      ((h.set fn (named r target)).set fn (complete r target)) () := by
    apply Exact.define
    intro endHeap reply
    rw [StringInstances.invoke_iff (p := saveChange fn (named r target)
      (true,(complete r target).base)) (Heap.get_set ..) rfl,ArrayInstances.save_iff (Heap.get_set ..)]
    rfl
  exact step _ _

/-- Exact private-function allocation and both own metadata properties.
This includes the [[InitialName]] slot write. -/
theorem create :
    Runs dispatch h (createBuiltinFunction r (.fromEntriesAdder target) 2 (.str JSString.empty))
      final out ↔ ∃ fn, h.objects fn = none ∧ final = prepared r h target fn ∧ out = .ok fn := by
  let init (fn : ObjectId) : Program ObjectId := do
    setFunctionLength fn (.ofInt 2)
    setFunctionName fn (.inl (.str JSString.empty))
    return fn
  have after (fn : ObjectId) :
      Exact dispatch (h.set fn (fresh r target)) (init fn) (prepared r h target fn) fn :=
    (length (Heap.get_set ..)).bind ((name (Heap.get_set ..)).bind (.done _ _ _))
  change Runs _ _ (Program.bind (alloc (fresh r target)) init) _ _ ↔ _
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,alloc,tail⟩
    obtain ⟨fn,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    exact ⟨_,free,(after fn _ _).mp tail⟩
  · rintro ⟨fn,free,rfl,rfl⟩
    exact ⟨_,_,ArrayInstances.alloc_iff.mpr ⟨fn,free,rfl,rfl⟩,(after fn).run⟩

/-- ToPropertyKey runs under the new adder context. Nested failures are
published here before IfAbruptCloseIterator can call return. -/
theorem invoke_adder (ok : Adder r h fn target) :
    dispatchCall dispatch (.object fn) recv [raw,value] h final out ↔
      ArrayPublic.observe r fn (add dispatch r target raw value) h final out := by
  rw [← run_call,run,ok.call_iff,wrap,GlobalAudit.restored]
  change (∃ m, Runs dispatch (enter h r fn)
      (exposeThrow r (fromEntriesAdder r target raw value)) m out ∧
      final = {m with contexts := h.contexts}) ↔ _
  rw [← run_add]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

/-- Once conversion succeeds, an intact ordinary target admits every
key, including "__proto__" and an already defined data property. -/
theorem after_conversion (plain : Plain (some r.objectProto) c) (live : h.objects target = some c)
    (k : Key) (v : Value) :
    Exact dispatch h (do createDataPropertyOrThrow target k v; return Value.undefined)
      (h.set target (put c k v)) .undefined :=
  (plain.define live k v).bind (.done _ _ _)

theorem direct (ok : Adder r h fn target) (plain : Plain (some r.objectProto) c)
    (live : h.objects target = some c) (k : Key) (v recv : Value) :
    Runs dispatch h (call (.object fn) recv [keyValue k,v]) (h.set target (put c k v))
      (.ok .undefined) := by
  apply ok.call_iff.mpr
  have work : Runs dispatch (enter h r fn) (fromEntriesAdder r target (keyValue k) v)
      ((enter h r fn).set target (put c k v)) (.ok .undefined) := by
    have define := after_conversion (initial := initial) (opts := opts) (host := host)
      (policy := policy) (h := enter h r fn) plain live k v
    cases k <;> exact define.run
  exact withContext_restores _ h _ _ _ _ (work.expose_normal r)

end Ecma262.Runtime.ObjectGrouping.Entries
