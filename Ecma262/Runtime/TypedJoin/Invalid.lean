module

public import Ecma262.Runtime.TypedJoin.Indexed
public import Ecma262.Runtime.TypedIndex.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- A typed view observed at one instant on a buffer without a
growable shared size block. Includes local resizable buffers. -/
structure Current (h : Heap) (o : ObjectId) (v : TypedArraySlots) (b : BufferSlots) : Prop where
  obj : ∃ c, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.typedArray = some v
  backing : ∃ d, h.objects v.buffer = some d ∧ d.buffer = some b
  localSize : b.growable = false

def sample (o : ObjectId) (v : TypedArraySlots) (b : BufferSlots) : TypedWitness :=
  ⟨o,v,if b.detached then none else some b.byteLength⟩

theorem Current.entered (now : Current h o v b) (r : Realm) (fn : ObjectId) :
    Current (enter h r fn) o v b := ⟨now.obj,now.backing,now.localSize⟩

theorem Current.measure (now : Current h o v b) (field : Metric) :
    TypedJoin.measure δ (.object o) field h z out ↔
      z = h ∧ out = .ok (field.value (sample o v b)) := by
  obtain ⟨_,found,_,slot⟩ := now.obj
  obtain ⟨_,seen,buf⟩ := now.backing
  rw [TypedJoin.measure,inspected found,slot]
  simp only [TypedIndex.run_witness,followed,TypedIndex.fixed_witness found slot seen buf now.localSize]
  constructor
  · rintro (⟨_,_,⟨rfl,eq⟩,tail⟩ | ⟨_,⟨_,eq⟩,_⟩) <;> cases eq
    exact tail
  · exact fun done => .inl ⟨_,_,⟨rfl,rfl⟩,done⟩

theorem Current.access (now : Current h o v b) (ins : Abstract r h) (field : Metric) :
    Runs dispatch h (TypedJoin.access r (.str field.label) (.object o)) z out ↔
      z = h ∧ out = .ok (field.value (sample o v b)) := by
  obtain ⟨fn,_,_,_,call⟩ := public_measure (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) field
  rw [call]
  exact installed_success fun _ _ => (now.entered r fn).measure field

theorem Current.validate (now : Current h o v b) :
    TypedIndex.validate δ (.object o) h z out ↔ z = h ∧
      out = (if (sample o v b).outOfBounds then .error (.fault .typeError) else .ok (sample o v b)) := by
  obtain ⟨_,found,_,slot⟩ := now.obj
  obtain ⟨_,seen,buf⟩ := now.backing
  exact TypedIndex.fixed_validate found slot seen buf now.localSize

theorem Current.lost (now : Current h o v b) (safe : i < 2^53) :
    Lost δ h o i ↔ (sample o v b).outOfBounds = true ∨ (sample o v b).length ≤ i := by
  obtain ⟨_,found,_,slot⟩ := now.obj
  obtain ⟨_,seen,buf⟩ := now.backing
  have key : typedIndex (.ofInt i) = some i :=
    (Index.typed_index_iff ..).mpr (Index.at_ofInt i safe)
  have computed (z : Heap) (out : Outcome Bool) :
      TypedIndex.valid δ o (.ofInt i) h z out ↔ z = h ∧
        out = .ok (!(sample o v b).outOfBounds && i < (sample o v b).length) := by
    simp only [TypedIndex.fixed_valid found slot seen buf now.localSize,key,Option.any_some,sample]
    rfl
  simp only [Lost,computed]
  cases bad : (sample o v b).outOfBounds <;> simp
  constructor
  · intro same
    have eq := (same h (.ok false) rfl).mpr rfl
    simpa using eq.symm
  · intro le z out
    simp [Nat.not_lt.mpr le]

theorem Current.reject (now : Current h o v b) (bad : (sample o v b).outOfBounds = true)
    (sep : Value) :
    (join δ r (.object o) sep h z out ↔ z = h ∧ out = .error (.fault .typeError)) ∧
    (locale δ r (.object o) h z out ↔ z = h ∧ out = .error (.fault .typeError)) := by
  simp [join,locale,followed,now.validate,bad]
  grind

def TypeError (r : Realm) (h z : Heap) (out : Outcome Value) : Prop :=
  ∃ id, h.objects id = none ∧ z = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
    out = .error (.thrown (.object id))

theorem observed_typeError
    (body : ∀ last res, sem (enter h r fn) last res ↔
      last = enter h r fn ∧ res = .error (.fault .typeError)) :
    ArrayPublic.observe r fn sem h z out ↔ TypeError r h z out := by
  cases out with
  | ok => simp [ArrayPublic.observe,body,TypeError]
  | error e =>
    simp only [ArrayPublic.observe,body,TypeError]
    constructor
    · rintro ⟨_,_,_,⟨rfl,eq⟩,pub,rfl⟩
      cases eq
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨id,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,.fault .typeError,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

/-- Invalid before entry gives a public TypeError without evaluating
the separator, preserving every existing identity. -/
theorem Current.rejected (now : Current h o v b) (ins : Abstract r h)
    (bad : (sample o v b).outOfBounds = true) (args : List Value) :
    (Runs dispatch h (TypedPublic.publicCall r (lit "join") (.object o) args) z out ↔
      TypeError r h z out) ∧
    (Runs dispatch h (TypedPublic.publicCall r (lit "toLocaleString") (.object o) args) z out ↔
      TypeError r h z out) := by
  obtain ⟨f,_,joined⟩ := public_join (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) args
  obtain ⟨g,_,localized⟩ := public_locale (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) args
  rw [joined,localized]
  exact ⟨observed_typeError fun _ _ => ((now.entered r f).reject bad _).1,
    observed_typeError fun _ _ => ((now.entered r g).reject bad .undefined).2⟩

end Ecma262.Runtime.TypedJoin
