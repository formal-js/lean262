module

public import Ecma262.Runtime.RealmStages.Errors
public import Ecma262.Runtime.Instances
public import Ecma262.Runtime.RegExpInstances
public import Ecma262.Runtime.StringInstances
public import Ecma262.Runtime.StandardObjects
public import Ecma262.Runtime.ReferenceRecords.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionInstances
open Collections ReferenceRecords Invariants
open StringInstances (Query invoke_iff)
open RegExpInstances (OrdinaryMethods)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

inductive Kind where
  | map | set
  deriving DecidableEq

namespace Kind
def ctor : Kind → Realm → ObjectId
  | .map => Realm.mapConstructor
  | .set => Realm.setConstructor

def prototype : Kind → Realm → ObjectId
  | .map => Realm.mapProto
  | .set => Realm.setProto

def code : Kind → Builtin
  | .map => .mapCtor
  | .set => .setCtor

def slot : Kind → RequiredSlot
  | .map => .MapData
  | .set => .SetData

def other : Kind → Kind
  | .map => .set
  | .set => .map

def payload : Kind → Type
  | .map => Value
  | .set => Unit

abbrev Data (k : Kind) := Entries k.payload

def readData : (k : Kind) → ObjectId → Program k.Data
  | .map => mapEntries
  | .set => setEntries

def store : (k : Kind) → Cell → k.Data → Cell
  | .map, c, xs => {c with mapStorage := some (.load xs)}
  | .set, c, xs => {c with setStorage := some (.load xs)}

def cell (k : Kind) (p : ObjectId) (xs : k.Data) : Cell :=
  k.store {base := Ordinary.create (some p)} xs

def blank (k : Kind) (p : ObjectId) := ordinaryWithSlots (some p) [k.slot.name]

def create : Kind → Realm → Option ObjectId → Value → Program ObjectId
  | .map => mapConstructor
  | .set => setConstructor
end Kind

variable {k : Kind} {δ : Dispatch} {h mid final : Heap} {o p target : ObjectId} {c : Cell}
    {r : Realm} {items : Value} {xs : k.Data} {out : Outcome ObjectId}

theorem initial_shape (k : Kind) (p : ObjectId) (xs : k.Data) :
    let cell := k.cell p xs
    Instances.FreshOrdinary cell p ∧ family cell = .ordinary ∧ cell.typedArray = none ∧
      cell.undefinedSlots = [] ∧ cell.hasInternalSlot k.slot = true ∧
      cell.hasInternalSlot k.other.slot = false ∧ cell.base.ownPropertyKeys = [] := by
  cases k <;> refine ⟨⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  all_goals exact List.Perm.eq_nil (ordinaryKeysPerm _)

theorem read_back (found : h.objects o = some (k.cell p xs)) :
    Runs δ h (k.readData o) h (.ok xs) ∧
    Runs δ h (requireInternalSlot (.object o) k.slot) h (.ok ()) ∧
    Runs δ h (requireInternalSlot (.object o) k.other.slot) h (.error (.fault .typeError)) ∧
    Runs δ h (k.other.readData o) h (.error (.fault .typeError)) := by
  cases k <;> exact ⟨.step (.read found) .done,require_present _ _ found rfl,
    require_absent _ _ found rfl,.step (.read found) .done⟩

theorem dispatch (ordinary : OrdinaryMethods δ) (k : Kind) (p : ObjectId) (xs : k.Data)
    (stack : ContextStack) (o : ObjectId) (m : Method α) :
    δ.body stack o (k.cell p xs) m = ordinaryBody o (k.cell p xs) m := by
  have shape := initial_shape k p xs
  exact ordinary _ _ _ _ shape.1.1 shape.2.2.1

theorem ecma_dispatch (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (k : Kind) (p : ObjectId) (xs : k.Data)
    (stack : ContextStack) (o : ObjectId) (m : Method α) :
    (ecmaDispatch caller opts host policy).body stack o (k.cell p xs) m =
      ordinaryBody o (k.cell p xs) m :=
  dispatch (RegExpInstances.ecma caller opts host policy) _ _ _ _ _ _

/-- Collection entries, even string and symbol keys, are never own
properties. Property accesses delegate to the selected prototype with
the original receiver, including arbitrary getter effects and errors. -/
theorem inherited (ordinary : OrdinaryMethods δ) (live : h.objects o = some (k.cell p xs))
    (key : Key) (recv : Value) :
    Query δ h (invoke o .getProto) (some p) ∧ Query δ h (invoke o .ownKeys) [] ∧
    Query δ h (invoke o (.own key)) none ∧
    behavesAs δ h (invoke o (.get key recv)) (invoke p (.get key recv)) := by
  have methods {α} (m : Method α) := dispatch ordinary k p xs h.contexts o m
  have base : Query δ h (invoke o .getProto) (some p) := by
    have m := methods .getProto
    have eq := (initial_shape k p xs).1.2.1
    rw [ordinaryBody,eq] at m
    exact fun _ _ => (invoke_iff live m).trans (Query.done _ _ _ _ _)
  have own : Query δ h (invoke o (.own key)) none := by
    have m := methods (.own key)
    rw [ordinaryBody,(initial_shape k p xs).1.2.2.2.1] at m
    exact fun _ _ => (invoke_iff live m).trans (Query.done _ _ _ _ _)
  refine ⟨base,?_,own,?_⟩
  · have m := methods .ownKeys
    rw [ordinaryBody,(initial_shape k p xs).2.2.2.2.2.2] at m
    exact fun _ _ => (invoke_iff live m).trans (Query.done _ _ _ _ _)
  · intro after result
    rw [invoke_iff live (p := ordinaryGet o key recv) (methods (.get key recv))]
    unfold ordinaryGet
    exact own.bind_iff.trans base.bind_iff

/-- The implementation fuses allocation with initialization of the one
internal slot. The intermediate object is not published to user code. -/
theorem initialized (k : Kind) (p : ObjectId) :
    (k.blank p).hasInternalSlot k.slot = true ∧
    (k.blank p).undefinedSlots = [k.slot.name] ∧
    k.store ((k.blank p).initializeSlots [k.slot.name]) [] = k.cell p [] := by
  refine ⟨Instances.requested_slot _ _ (.head _) _,?_⟩
  cases k <;> exact ⟨rfl,rfl⟩

theorem fuse (fresh : h.objects o = none) (k : Kind) (p : ObjectId) :
    (h.set o (k.blank p)).set o (k.cell p []) = h.set o (k.cell p []) := by
  have equal : (k.blank p).base = (k.cell p []).base := by cases k <;> rfl
  have unbuffered : (k.blank p).buffer = none := by cases k <;> rfl
  simp only [Heap.set,fresh,ite_true,equal,Heap.writeGuards_none]
  congr 1
  · exact Heap.writeGuards_unchanged o _ _ h.guards (fun g => by rw [equal]; exact Ecma262.Runtime.Enumeration.Guard.write_self g o _)
  · funext i
    by_cases eq : i = o <;> simp [eq,fresh,unbuffered]
  · funext i
    by_cases eq : i = o <;> simp [eq]

def initializeData (k : Kind) (o : ObjectId) : Program ObjectId := do
  let c ← read o
  write o (k.store (c.initializeSlots [k.slot.name]) [])
  return o

theorem as_two_steps (k : Kind) (p : ObjectId) :
    run δ (alloc (k.cell p [])) =
      run δ (Program.bind (alloc (k.blank p)) (initializeData k)) := by
  funext start finish result
  apply propext
  simp only [initializeData,Bind.bind,pure,run_bind,run_read,run_write,run_done,run_alloc]
  constructor
  · rintro ⟨obj,fresh,rfl,rfl⟩
    have present := Heap.get_set start obj (k.blank p)
    refine .inl ⟨_,_,⟨obj,fresh,rfl,rfl⟩,.inl ⟨_,_,⟨_,present,rfl,rfl⟩,
      .inl ⟨_,_,⟨⟨_,present⟩,rfl,rfl⟩,?_,rfl⟩⟩⟩
    rw [(initialized k p).2.2,fuse fresh]
  · rintro (⟨mid,obj,⟨_,fresh,rfl,eq⟩,follow⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      rcases follow with ⟨_,_,⟨_,live,rfl,eq⟩,next⟩|⟨_,⟨_,_,_,bad⟩,_⟩
      · cases eq
        rw [Heap.get_set] at live
        cases live
        rcases next with ⟨_,_,⟨_,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,bad⟩,_⟩
        · exact ⟨_,fresh,by rw [(initialized k p).2.2,fuse fresh],rfl⟩
        · cases bad
      · cases bad
    · cases eq

def Kind.adder : Kind → Key
  | .map => key "set"
  | .set => key "add"

/-- The remaining computation begins at the first observable read of
the fresh object. An inherited getter or adder can change its prototype
or properties, or throw. -/
def populate (k : Kind) (r : Realm) (items : Value) (o : ObjectId) : Program ObjectId := do
  if items = .undefined ∨ items = .null then return o
  let adder ← get o k.adder
  unless ← isCallable adder do return ← .raise .typeError
  match k with
  | .map =>
    let _ ← addEntriesFromIterable r o items adder
    return o
  | .set =>
    let it ← getSyncIterator r items
    Program.repeatFrom () fun _ => do
      let some v ← it.takeValue r | return .inr o
      let _ ← it.onAbrupt r (call adder (.object o) [v])
      return .inl ()

theorem create_eq (k : Kind) (r : Realm) (target : ObjectId) (items : Value) :
    k.create r (some target) items =
      Program.bind (getPrototypeFromConstructor r target k.prototype) fun p =>
        Program.bind (alloc (k.cell p [])) (populate k r items) := by
  cases k <;> rfl

theorem constructor_steps (k : Kind) (r : Realm) (target : ObjectId) (items : Value) :
    run δ (k.create r (some target) items) =
      run δ (Program.bind (ordinaryCreateFromConstructor r target k.prototype [k.slot.name])
        (fun obj => Program.bind (initializeData k obj) (populate k r items))) := by
  rw [create_eq]
  simp only [ordinaryCreateFromConstructor,Bind.bind,Program.bind_assoc,ordinaryObjectCreateWithSlots]
  rw [run_bind,run_bind]
  congr 1
  funext proto
  rw [run_bind,as_two_steps,← run_bind,Program.bind_assoc]
  rfl

/-- Exact execution, including inherited adder lookup failures, iterator
closing and arbitrary effects of user code. A failure in prototype
selection occurs before the object is allocated. -/
theorem execution :
    Runs δ h (k.create r (some target) items) final out ↔
      (∃ before p obj, Runs δ h (getPrototypeFromConstructor r target k.prototype) before (.ok p) ∧
        before.objects obj = none ∧
        Runs δ (before.set obj (k.cell p [])) (populate k r items obj) final out) ∨
      ∃ e, Runs δ h (getPrototypeFromConstructor r target k.prototype) final (.error e) ∧
        out = .error e := by
  rw [create_eq,Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨before,p,lookup,next⟩
    rw [Conventions.question_iff] at next
    rcases next with ⟨_,obj,allocated,tail⟩|⟨e,impossible,_⟩
    · obtain ⟨fresh,rfl⟩ := Instances.alloc_iff.mp allocated
      exact ⟨_,_,_,lookup,fresh,tail⟩
    · change run δ _ _ _ _ at impossible
      rw [run_alloc] at impossible
      obtain ⟨_,_,_,bad⟩ := impossible
      contradiction
  · rintro ⟨_,_,_,lookup,fresh,tail⟩
    exact ⟨_,_,lookup,Runs.bind_normal (.step (.alloc fresh) .done) tail⟩

theorem empty_iff (empty : items = .undefined ∨ items = .null) :
    Runs δ h (k.create r (some target) items) final (.ok o) ↔
      ∃ before p, Runs δ h (getPrototypeFromConstructor r target k.prototype) before (.ok p) ∧
        before.objects o = none ∧ final = before.set o (k.cell p []) := by
  rw [execution]
  have done (obj) : populate k r items obj = .done obj := by
    simp only [populate,empty,↓reduceIte]; rfl
  simp only [done,Program.done,EnvironmentRecords.finish_iff,Except.ok.injEq,reduceCtorEq,
    and_false,exists_false,or_false]
  constructor
  · rintro ⟨_,_,_,lookup,fresh,eq,rfl⟩
    exact ⟨_,_,lookup,fresh,eq⟩
  · rintro ⟨_,_,lookup,fresh,eq⟩
    exact ⟨_,_,_,lookup,fresh,eq,rfl⟩

theorem missing_target (k : Kind) (items : Value) :
    Runs δ h (k.create r none items) h (.error (.fault .typeError)) := by
  cases k <;> exact .done

theorem select_object (k : Kind) (r : Realm)
    (lookup : Runs δ h (get target (key "prototype")) mid (.ok (.object p))) :
    Runs δ h (getPrototypeFromConstructor r target k.prototype) mid (.ok p) :=
  Runs.bind_normal lookup .done

theorem select_default (k : Kind) (r owner : Realm) {v : Value} {after : Heap}
    (lookup : Runs δ h (get target (key "prototype")) mid (.ok v))
    (primitive : ∀ p, v ≠ .object p)
    (realm : Runs δ mid (getFunctionRealm r target) after (.ok owner)) :
    Runs δ h (getPrototypeFromConstructor r target k.prototype) after (.ok (k.prototype owner)) := by
  apply Runs.bind_normal lookup
  cases v <;> first | exact Runs.bind_normal realm .done | exact (primitive _ rfl).elim

theorem realm_of (r owner : Realm) (live : h.objects target = some c)
    (found : c.realm = some owner) : Runs δ h (getFunctionRealm r target) h (.ok owner) := by
  refine .loop (.stop (.step (.read live) ?_)) .done
  simp only [Program.bind,found]
  exact .done

theorem lookup_error (k : Kind) (r : Realm) (items : Value) {e : Abrupt}
    (failed : Runs δ h (get target (key "prototype")) final (.error e)) :
    Runs δ h (k.create r (some target) items) final (.error e) :=
  execution.mpr (.inr ⟨_,Runs.bind_abrupt failed,rfl⟩)

/-- The constructor dispatch itself, including the creation realm
chosen by the built-in function and the restoration of the caller's
context. The new target can be a different constructor. -/
structure Installed (k : Kind) (r : Realm) (c : Cell) : Prop where
  code : c.flavor = .builtin k.code
  realm : c.realm = some r
  enabled : c.constructor = true

def context (r : Realm) (fn : ObjectId) : ExecutionContext := {realm := r,function := some fn}

def enter (h : Heap) (r : Realm) (fn : ObjectId) : Heap :=
  {h with contexts := context r fn :: h.contexts}

variable {caller : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {fn : ObjectId} {args : List Value} {nt : Option ObjectId}

theorem construct_normal (live : h.objects fn = some c) (installed : Installed k r c)
    (run : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (k.create r (some (nt.getD fn)) (argument args 0)) final (.ok o)) :
    Runs (ecmaDispatch caller opts host policy) h (construct fn args nt)
      {final with contexts := h.contexts} (.ok o) := by
  let action := k.create r (some (nt.getD fn)) (argument args 0)
  have inner := withContext_restores _ h final (context r fn) _ _ (run.expose_normal r)
  refine .step (.invoke live (body := withContext (context r fn) (exposeThrow r action))
    ?_ inner) .done
  simp only [ecmaDispatch,runtimeDispatch,installed.code,builtinBody,installed.realm,
    installed.enabled,↓reduceIte]
  cases k <;> rfl

theorem construct_empty (live : h.objects fn = some c) (installed : Installed k r c)
    (empty : argument args 0 = .undefined ∨ argument args 0 = .null)
    (chosen : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (getPrototypeFromConstructor r (nt.getD fn) k.prototype) mid (.ok p))
    (fresh : mid.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (construct fn args nt)
      {(mid.set o (k.cell p [])) with contexts := h.contexts} (.ok o) :=
  construct_normal live installed ((empty_iff empty).mpr ⟨_,_,chosen,fresh,rfl⟩)

theorem builtin_get {value : Value} {w e b : Bool} {owner : Realm} {code : Builtin}
    (live : h.objects target = some c) (builtin : c.flavor = .builtin code)
    (own : c.base.own (key "prototype") = some ⟨.data value w,e,b⟩) :
    Runs (ecmaDispatch caller opts host policy) (enter h owner fn) (get target (key "prototype"))
      (enter h owner fn) (.ok value) := by
  let start := enter h owner fn
  let δ := ecmaDispatch caller opts host policy
  have body {α} (m : Method α) :
      δ.body start.contexts target c m = builtinBody target c code m opts := by
    simp only [δ,ecmaDispatch,runtimeDispatch,builtin]
  have property : Runs δ start (invoke target (.own (key "prototype"))) start
      (.ok (some ⟨.data value w,e,b⟩)) := by
    rw [invoke_iff (p := .done (c.base.own (key "prototype"))) (h := start) (c := c)
      live (body (.own _)),own]
    exact .done
  unfold get
  rw [invoke_iff (p := ordinaryGet target _ _) (h := start) (c := c) live (body (.get _ _))]
  exact Runs.bind_normal property .done

theorem intrinsic_new (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (live : h.objects (k.ctor r) = some c)
    (installed : Installed k r c) (link : StandardObjects.pointsTo h (k.ctor r)
      (key "prototype") (k.prototype r)) (fresh : h.objects o = none)
    (empty : argument args 0 = .undefined ∨ argument args 0 = .null) :
    Runs (ecmaDispatch caller opts host policy) h (construct (k.ctor r) args)
      (h.set o (k.cell (k.prototype r) [])) (.ok o) := by
  obtain ⟨w,e,b,prop⟩ := link
  simp only [StandardObjects.own,live,Option.bind_some] at prop
  exact construct_empty (nt := none) (mid := enter h r (k.ctor r)) live installed empty
    (select_object _ _ (builtin_get live installed.code prop)) fresh


private theorem exhausted {body : Unit → Program (Unit ⊕ ObjectId)}
    (loop : Runs δ h (Program.repeatFrom () body) final (.ok o)) :
    ∃ before, Runs δ before (body ()) final (.ok (.inr o)) := by
  have all {σ β : Type} {step : σ → Program (σ ⊕ β)} {s : σ}
      {answer : Outcome β} (chain : Repeats δ h s step final answer) :
      ∃ start x, Runs δ start (step x) final (answer.map Sum.inr) := by
    clear loop
    induction chain using Repeats.rec
      (motive_1 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ => True)
      (motive_4 := fun _ _ _ _ _ _ => True)
      (motive_5 := fun _ _ _ _ _ => True) with
    | stop step _ => exact ⟨_,_,step⟩
    | abrupt step _ => exact ⟨_,_,step⟩
    | more _ _ _ ih => exact ih
    | _ => trivial
  obtain ⟨_,_,last⟩ := all (Conventions.repeat_iff.mp loop)
  exact ⟨_,last⟩

theorem identity {obj : ObjectId} (success : Runs δ h (populate k r items obj) final (.ok o)) :
    o = obj := by
  unfold populate at success
  split at success
  · cases success; rfl
  obtain ⟨_,adder,_,use⟩ := Ecma262.Runtime.Conventions.bind_ok_split success
  obtain ⟨_,ok,_,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split use
  cases ok
  · cases run
  cases k with
  | map =>
    obtain ⟨_,_,_,done⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    cases done
    rfl
  | set =>
    obtain ⟨_,it,_,loop⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    obtain ⟨_,last⟩ := exhausted loop
    obtain ⟨_,next,_,nextStep⟩ := Ecma262.Runtime.Conventions.bind_ok_split last
    cases next with
    | none => cases nextStep; rfl
    | some v =>
      obtain ⟨_,_,_,done⟩ := Ecma262.Runtime.Conventions.bind_ok_split nextStep
      cases done

/-- A successful constructor returns the very object allocated by
OrdinaryCreateFromConstructor, even if an iterator or adder mutates it.
The shape claim applies at the first observable instant. -/
theorem success_iff :
    Runs δ h (k.create r (some target) items) final (.ok o) ↔
      ∃ before p, Runs δ h (getPrototypeFromConstructor r target k.prototype) before (.ok p) ∧
        before.objects o = none ∧
        Runs δ (before.set o (k.cell p [])) (populate k r items o) final (.ok o) := by
  rw [execution]
  constructor
  · rintro (⟨_,_,obj,proto,fresh,run⟩|⟨_,_,bad⟩)
    · cases identity run
      exact ⟨_,_,proto,fresh,run⟩
    · contradiction
  · rintro ⟨_,_,proto,fresh,run⟩
    exact .inl ⟨_,_,_,proto,fresh,run⟩


def Kind.entry (k : Kind) (r : Realm) : RealmStages.Entry :=
  .function (k.ctor r) k.code r.functionProto 0 (match k with | .map => lit "Map" | .set => lit "Set")

theorem named (k : Kind) (r : Realm) : Installed k r ((k.entry r).cell r) := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

/-- Recover the actual built-in code identity from the named allocation
batch. The later method installations add properties to these cells. -/
theorem initial_allocation (k : Kind) (ready : RealmStages.Ready h (RealmStages.initial r)) :
    let endState := RealmStages.build r h (RealmStages.initial r)
    Runs (RealmStages.stageDispatch r) h (RealmStages.batch r (RealmStages.initial r))
      endState (.ok ()) ∧
    endState.objects (k.ctor r) = some ((k.entry r).cell r) ∧
    endState.objects (k.prototype r) = some {base := Ordinary.create (some r.objectProto)} := by
  intro endState
  refine ⟨RealmStages.batch_success _ _ _ ready,?_,?_⟩
  · refine RealmStages.inside r h _ ready.1 (k.entry r) ?_
    cases k <;> repeat first | exact .head _ | apply List.Mem.tail
  · refine RealmStages.inside r h _ ready.1
      (.object (k.prototype r) {base := Ordinary.create (some r.objectProto)}) ?_
    cases k <;> repeat first | exact .head _ | apply List.Mem.tail

theorem pair (k : Kind) (r : Realm) :
    (k.ctor r,k.prototype r) ∈ StandardObjects.prototypePairs r := by
  cases k <;> repeat first | exact .head _ | apply List.Mem.tail

theorem installed_new {before global : Heap} {v : ObjectId} {options : StandardObjects.Options}
    (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (state : StandardObjects.InitialState r before h global v options)
    (live : h.objects (k.ctor r) = some c) (tag : c.flavor = .builtin k.code)
    (fresh : h.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (construct (k.ctor r))
      (h.set o (k.cell (k.prototype r) [])) (.ok o) := by
  have kind : Installed k r c := by
    let i := match k with | .map => Intrinsic.Map | .set => Intrinsic.Set
    have eq : i.get r = k.ctor r := by cases k <;> rfl
    have mem : i ∈ StandardObjects.Constructors := by cases k <;> decide +kernel
    obtain ⟨cell,found,_,_,_,_,owner,_,_,_,_,_,enabled,_⟩ := state.functions.1 i mem
    rw [eq,live] at found
    cases found
    exact ⟨tag,owner,enabled⟩
  exact intrinsic_new caller opts host policy live kind
    (state.prototypes.2.1 _ (pair k r)).1 fresh (.inl rfl)

theorem overridden (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (live : h.objects fn = some c) (installed : Installed k r c)
    (lookup : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (get target (key "prototype")) mid (.ok (.object p))) (fresh : mid.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (construct fn [] (some target))
      {(mid.set o (k.cell p [])) with contexts := h.contexts} (.ok o) :=
  construct_empty live installed (.inl rfl) (select_object k r lookup) fresh

theorem fallback (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (live : h.objects fn = some c) (installed : Installed k r c)
    {owner : Realm} {v : Value} {ownerCell : Cell}
    (lookup : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (get target (key "prototype")) mid (.ok v)) (primitive : ∀ p, v ≠ .object p)
    (found : mid.objects target = some ownerCell) (realm : ownerCell.realm = some owner)
    (fresh : mid.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (construct fn [] (some target))
      {(mid.set o (k.cell (k.prototype owner) [])) with contexts := h.contexts} (.ok o) :=
  construct_empty live installed (.inl rfl)
    (select_default k r owner lookup primitive (realm_of r owner found realm)) fresh


namespace Kind

def mutator : Kind → Builtin
  | .map => .map .set
  | .set => .set .add

def applyAdder : Kind → Realm → ObjectId → List Value → Program Value
  | .map, r, o, args => ClosureIterators.mapMethod r .set (.object o) args
  | .set, r, o, args => ClosureIterators.setMethod r .add (.object o) args

def insert : (k : Kind) → k.Data → List Value → k.Data
  | .map, xs, args => put (argument args 0) (argument args 1) xs
  | .set, xs, args => setAdd xs (argument args 0)

def readSize : Kind → Realm → ObjectId → Program Value
  | .map, r, o => ClosureIterators.mapMethod r .size (.object o) []
  | .set, r, o => ClosureIterators.setMethod r .size (.object o) []

end Kind

/-- The actual adder changes the list in its typed slot. This still
holds for entries addressed by symbols, canonicalized zeros, or keys
spelled like ordinary property names. -/
theorem insert (live : h.objects o = some (k.cell p xs)) (args : List Value) :
    Runs δ h (k.applyAdder r o args) (h.set o (k.cell p (k.insert xs args))) (.ok (.object o)) := by
  cases k <;> exact .step (.read live) (.step (.read live) (.step (.write live) .done))

theorem add_call (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (live : h.objects o = some (k.cell p xs))
    (method : h.objects fn = some c) (code : c.flavor = .builtin k.mutator)
    (owner : c.realm = some r) (callable : c.callable = true) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args)
      (h.set o (k.cell p (k.insert xs args))) (.ok (.object o)) := by
  let δ := ecmaDispatch caller opts host policy
  let start := enter h r fn
  let after := start.set o (k.cell p (k.insert xs args))
  have inner : Runs δ start (k.applyAdder r o args) after (.ok (.object o)) := insert (h := start) live args
  have restored := withContext_restores δ h after (context r fn) _ _ (inner.expose_normal r)
  refine .step (.read method) ?_
  simp only [Program.bind,callable]
  refine .step (.invoke method (body := withContext (context r fn) (exposeThrow r
    (k.applyAdder r o args))) ?_ restored) .done
  simp only [ecmaDispatch,runtimeDispatch,code,builtinBody,owner]
  cases k <;> rfl

theorem size_and_brand (live : h.objects o = some (k.cell p xs)) (r : Realm) :
    Runs δ h (k.readSize r o) h (.ok (.number (sizeValue xs))) ∧
    Runs δ h (k.other.readSize r o) h (.error (.fault .typeError)) := by
  cases k <;> exact ⟨.step (.read live) .done,.step (.read live) .done⟩

theorem bad_adder (ordinary : OrdinaryMethods δ) (live : h.objects o = some (k.cell p []))
    (nonempty : ¬(items = .undefined ∨ items = .null))
    (lookup : Runs δ h (invoke p (.get k.adder (.object o))) mid (.ok adder))
    (bad : Runs δ mid (isCallable adder) final (.ok false)) :
    Runs δ h (populate k r items o) final (.error (.fault .typeError)) := by
  have read := ((inherited ordinary live k.adder (.object o)).2.2.2 _ _).mpr lookup
  simp only [populate,nonempty,↓reduceIte]
  exact Runs.bind_normal read (Runs.bind_normal bad .done)

theorem getter_error (ordinary : OrdinaryMethods δ) (live : h.objects o = some (k.cell p []))
    (nonempty : ¬(items = .undefined ∨ items = .null))
    (lookup : Runs δ h (invoke p (.get k.adder (.object o))) final (.error e)) :
    Runs δ h (populate k r items o) final (.error e) := by
  simp only [populate,nonempty,↓reduceIte]
  exact Runs.bind_abrupt (((inherited ordinary live k.adder (.object o)).2.2.2 _ _).mpr lookup)

def linked (k : Kind) (r : Realm) (c : Cell) : Cell :=
  RealmStages.data c (key "prototype") (.object (k.prototype r)) false false

/-- The first operation of installCollectionConstructor writes the
non-writable, non-configurable prototype. This applies after additional
constructor methods (Map.groupBy) have already been installed. -/
theorem link (live : h.objects (k.ctor r) = some c) (installed : Installed k r c)
    (ext : c.base.extensible = true) (absent : c.base.own (key "prototype") = none) :
    let after := h.set (k.ctor r) (linked k r c)
    Runs (RealmStages.stageDispatch r) h
      (installData (k.ctor r) (key "prototype") (.object (k.prototype r)) false false) after (.ok ()) ∧
    Installed k r (linked k r c) ∧
    StandardObjects.own after (k.ctor r) (key "prototype") =
      some ⟨.data (.object (k.prototype r)) false,false,false⟩ ∧
    ∀ caller opts host policy o, after.objects o = none →
      Runs (ecmaDispatch caller opts host policy) after (construct (k.ctor r))
        (after.set o (k.cell (k.prototype r) [])) (.ok o) := by
  intro after
  have current : Installed k r (linked k r c) :=
    ⟨installed.code,installed.realm,installed.enabled⟩
  have own : StandardObjects.own after (k.ctor r) (key "prototype") =
      some ⟨.data (.object (k.prototype r)) false,false,false⟩ := by
    simp [StandardObjects.own,after,Heap.get_set,linked,RealmStages.data,Ordinary.put]
  exact ⟨RealmStages.add_data _ _ _ _ _ _ _ _ live ⟨ext,.inr ⟨_,installed.code⟩⟩ absent,
    current,own,fun caller opts host policy _ fresh =>
      intrinsic_new caller opts host policy (Heap.get_set ..) current ⟨_,_,_,own⟩ fresh (.inl rfl)⟩

theorem shape_after_property (k : Kind) (p : ObjectId) (xs : k.Data) (base : Ordinary) :
    let c := {k.cell p xs with base}
    family c = .ordinary ∧ c.hasInternalSlot k.slot = true ∧
    (∀ δ h o, h.objects o = some c → Runs δ h (k.readData o) h (.ok xs)) := by
  cases k <;> exact ⟨rfl,rfl,fun _ _ _ live => .step (.read live) .done⟩

end Ecma262.Runtime.CollectionInstances
