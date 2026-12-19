module

public import Ecma262.Runtime.BooleanAudit.Frame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o p fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {b : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FundamentalConstructors (booleanHeap)
open ReferenceRecords (run run_bind run_done run_alloc run_write followed allocate writeSlot)
variable {other : Realm} {target proto : ObjectId} {value : Value}

/-- The requested slot exists with the undefined marker on the fresh
cell. Initialization retires it and installs the typed value. -/
def pending (proto : ObjectId) := ordinaryWithSlots (some proto) ["BooleanData"]

theorem slots (proto : ObjectId) (b : Bool) :
    (pending proto).undefinedSlots = ["BooleanData"] ∧
    (pending proto).primitive = none ∧
    {(pending proto).initializeSlots ["BooleanData"] with primitive := some (.boolean b)} =
      Instances.wrapper proto (.boolean b) ∧
    (Instances.wrapper proto (.boolean b)).undefinedSlots = [] ∧
    Instances.FreshOrdinary (Instances.wrapper proto (.boolean b)) proto :=
  ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩⟩

private def initializeBox (o : ObjectId) (b : Bool) : Program ObjectId := do
  write o {(← read o).initializeSlots ["BooleanData"] with primitive := some (.boolean b)}
  return o

private theorem initialize_exact :
    TemplateAudit.Exact δ (h.set o (pending proto)) (initializeBox o b)
      (booleanHeap h o proto b) o := by
  intro last out
  simp only [initializeBox,Bind.bind,CollectionKeys.Methods.read_at (Heap.get_set ..),
    ProxyAudit.exact_bind (ProxyAudit.write_exact (Heap.get_set ..) _)]
  exact ArrayInstances.done_iff

private def make (proto : ObjectId) (b : Bool) : Program ObjectId :=
  Program.bind (alloc (pending proto)) fun obj => initializeBox obj b

private theorem make_iff :
    Runs δ h (make proto b) final out ↔
      ∃ id, h.objects id = none ∧ final = booleanHeap h id proto b ∧ out = .ok id := by
  unfold make
  rw [Conventions.question_iff]
  have allocation {after result} :
      Runs δ h (alloc (pending proto)) after result ↔
      ∃ id, h.objects id = none ∧ after = h.set id (pending proto) ∧ result = .ok id := by
    change run _ _ _ _ _ ↔ _
    rw [run_alloc]
    rfl
  constructor
  · rintro (⟨_,id,step,rest⟩|⟨_,step,_⟩)
    · obtain ⟨_,free,rfl,eq⟩ := allocation.mp step
      cases eq
      exact ⟨id,free,(initialize_exact _ _).mp rest⟩
    · obtain ⟨_,_,_,bad⟩ := allocation.mp step
      contradiction
  · rintro ⟨id,free,rfl,rfl⟩
    exact .inl ⟨_,id,allocation.mpr ⟨id,free,rfl,rfl⟩,initialize_exact.run⟩

/-- Every successful prototype lookup is followed only by allocation,
a slot read and the initializing write. No user operation sees the
temporary cell. A failing prototype lookup skips allocation altogether. -/
theorem boxed_iff :
    Runs δ h (boxed r target Realm.booleanProto (.boolean b)) final out ↔
      (∃ after proto id, Runs δ h (getPrototypeFromConstructor r target Realm.booleanProto)
        after (.ok proto) ∧ after.objects id = none ∧
        final = booleanHeap after id proto b ∧ out = .ok id) ∨
      ∃ err, Runs δ h (getPrototypeFromConstructor r target Realm.booleanProto)
        final (.error err) ∧ out = .error err := by
  have eq : boxed r target Realm.booleanProto (.boolean b) =
      Program.bind (getPrototypeFromConstructor r target Realm.booleanProto)
        (fun proto => make proto b) := by
    simp only [boxed,ordinaryCreateFromConstructor,Bind.bind,Program.bind_assoc]
    rfl
  rw [eq,Conventions.question_iff]
  simp only [make_iff,exists_and_left]

theorem constructor_call (ins : Installed r h) :
    Runs dispatch h (call (.object r.booleanConstructor) recv args) h
      (.ok (.boolean ((argument args 0).toBoolean r.options.web))) := by
  obtain ⟨c,live,_,_,yes,_⟩ := ins.ctor.present
  change h.objects r.booleanConstructor = some c at live
  change Runs _ _ (Program.bind (read r.booleanConstructor) fun c =>
    if c.callable then invoke r.booleanConstructor (.call recv args) else .raise .typeError) _ _
  rw [CollectionKeys.Methods.read_at live,yes,ite_eq_left rfl]
  exact FundamentalConstructors.boolean_call ins.ctor _ _

theorem direct_roundtrip (ins : Installed r h) (methods : Installed other h)
    (free : h.objects o = none) (args extra : List Value) :
    let b := (argument args 0).toBoolean r.options.web
    let final := booleanHeap h o r.booleanProto b
    Runs dispatch h (construct r.booleanConstructor args) final (.ok o) ∧
    Runs dispatch final (publicCall other .valueOf (.object o) extra) final (.ok (.boolean b)) ∧
    Runs dispatch final (publicCall other .toString (.object o) extra) final
      (.ok (.string (if b then lit "true" else lit "false"))) := by
  intro b final
  exact ⟨FundamentalConstructors.boolean_direct ins.ctor free _,
    borrowed_box (methods.boxed free _ b) (Heap.get_set ..) rfl⟩


section PublicConstruction
variable {nt : Option ObjectId} {e : Abrupt}

theorem construct_ok (ins : Installed r h) :
    Runs dispatch h (construct r.booleanConstructor args nt) final (.ok o) ↔
    ∃ m proto, Runs dispatch (FundamentalConstructors.entered h r .boolean)
        (getPrototypeFromConstructor r (nt.getD r.booleanConstructor) Realm.booleanProto)
        m (.ok proto) ∧ m.objects o = none ∧
      final = {booleanHeap m o proto ((argument args 0).toBoolean r.options.web) with
        contexts := h.contexts} := by
  change Runs _ _ (construct (FundamentalConstructors.Kind.ctor .boolean r) args nt) _ _ ↔ _
  refine ins.ctor.construct.trans ?_
  simp only [FundamentalConstructors.boundary,GlobalAudit.restored,BufferConstructors.exposed_ok,
    FundamentalConstructors.onNew,boxed_iff,reduceCtorEq,and_false,exists_false,or_false]
  constructor
  · rintro ⟨_,⟨m,proto,id,inheritance,free,rfl,eq⟩,rfl⟩
    cases eq
    exact ⟨m,proto,inheritance,free,rfl⟩
  · rintro ⟨m,proto,inheritance,free,rfl⟩
    exact ⟨_,⟨m,proto,o,inheritance,free,rfl,rfl⟩,rfl⟩

theorem construct_error (ins : Installed r h) :
    Runs dispatch h (construct r.booleanConstructor args nt) final (.error e) ↔
    ∃ m reason last, Runs dispatch (FundamentalConstructors.entered h r .boolean)
        (getPrototypeFromConstructor r (nt.getD r.booleanConstructor) Realm.booleanProto)
        m (.error reason) ∧ CollectionAbrupt.Published r m reason last e ∧
      final = {last with contexts := h.contexts} := by
  change Runs _ _ (construct (FundamentalConstructors.Kind.ctor .boolean r) args nt) _ _ ↔ _
  refine ins.ctor.construct.trans ?_
  simp only [FundamentalConstructors.boundary,GlobalAudit.restored,CollectionAbrupt.expose_error,
    FundamentalConstructors.onNew,boxed_iff,reduceCtorEq,and_false,exists_false,false_or,
    Except.error.injEq,exists_eq_right']
  constructor
  · rintro ⟨last,⟨m,reason,failed,pub⟩,back⟩
    exact ⟨m,reason,last,failed,pub,back⟩
  · rintro ⟨m,reason,last,failed,pub,back⟩
    exact ⟨last,⟨m,reason,failed,pub⟩,back⟩

/-- A custom newTarget may run arbitrary code during prototype lookup.
Once construction returns, the wrapper has a Boolean slot even if the
chosen prototype is unrelated to either realm's Boolean prototype. -/
theorem after_construct (ins : Installed r h) (constructed :
    Runs dispatch h (construct r.booleanConstructor args nt) final (.ok o))
    (methods : Installed other final) (op : Op) (extra : List Value) :
    Runs dispatch final (publicCall other op (.object o) extra) final
      (.ok (op.result ((argument args 0).toBoolean r.options.web))) := by
  obtain ⟨m,proto,_,_,rfl⟩ := (construct_ok ins).mp constructed
  apply success methods
  exact object (Heap.get_set _ _ (Instances.wrapper proto (.boolean _)))

end PublicConstruction


/-- ToBoolean's web-compatibility insertion point is a host predicate
on the identity. This test is independent of ThisBooleanValue. -/
theorem object_truth (r : Realm) (id : ObjectId) :
    (Value.object id).toBoolean r.options.web = false ↔
      r.options.web.enabled = true ∧ r.options.web.hasIsHTMLDDA id = true := by
  simp [Value.toBoolean]

theorem htmlDDA (ins : Installed r h) (free : h.objects o = none) (id : ObjectId)
    (enabled : r.options.web.enabled = true) (marked : r.options.web.hasIsHTMLDDA id = true) :
    let inputs := .object id :: args
    let after := booleanHeap h o r.booleanProto false
    Runs dispatch h (call (.object r.booleanConstructor) recv inputs) h (.ok (.boolean false)) ∧
    Runs dispatch h (construct r.booleanConstructor inputs) after (.ok o) ∧
    Runs dispatch after (publicCall r .valueOf (.object o)) after (.ok (.boolean false)) ∧
    Runs dispatch after (publicCall r .toString (.object o)) after (.ok (.string (lit "false"))) := by
  intro inputs after
  have eq : (argument inputs 0).toBoolean r.options.web = false :=
    (object_truth _ _).mpr ⟨enabled,marked⟩
  have use := direct_roundtrip (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins ins free inputs []
  have normal := constructor_call (initial := initial) (opts := opts) (host := host)
    (policy := policy) (recv := recv) (args := inputs) ins
  rw [eq] at normal use
  exact ⟨normal,use⟩

/-- For a normal Boolean object such as new Boolean(false), calling
Boolean on the wrapper and calling valueOf have different results. The
host-side condition records that this allocation is not an HTMLDDA object. -/
theorem false_wrapper (ins : Installed r h) (free : h.objects o = none)
    (ordinary : ¬(r.options.web.enabled = true ∧ r.options.web.hasIsHTMLDDA o = true)) :
    let after := booleanHeap h o r.booleanProto false
    Runs dispatch h (construct r.booleanConstructor [.boolean false]) after (.ok o) ∧
    Runs dispatch after (publicCall r .valueOf (.object o)) after (.ok (.boolean false)) ∧
    Runs dispatch after (call (.object r.booleanConstructor) recv [.object o]) after
      (.ok (.boolean true)) := by
  intro after
  have truth : (argument [.object o] 0).toBoolean r.options.web = true := by
    change (Value.object o).toBoolean r.options.web = true
    cases eq : (Value.object o).toBoolean r.options.web with
    | true => rfl
    | false => exact (ordinary ((object_truth _ _).mp eq)).elim
  obtain ⟨made,read,_⟩ := direct_roundtrip (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins ins free [.boolean false] []
  refine ⟨made,read,?_⟩
  rw [← truth]
  exact constructor_call (ins.boxed free _ false)

end Ecma262.Runtime.BooleanAudit
