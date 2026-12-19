module

public import Ecma262.Runtime.Uint8Audit.Public

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Uint8 TypedConstructors StandardObjects
open WeakConstructors (enter)
open BufferConstructors (blank filled localSlots)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h mid base final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o id buf opt : ObjectId}
  {access : SharedAccess} {s : JSString} {res : DecodeResult} {n : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- These two constructor prototype properties are the only existing
properties read by allocation, including when the method is borrowed. -/
structure Prototypes (r : Realm) (h : Heap) : Prop where
  array : ∃ c, h.objects (r.typedConstructor .u8) = some c ∧
    c.flavor = .builtin (.typedArrayCtor (some .u8)) ∧
    c.base.own (key "prototype") = some (constant.data (.object (r.typedProto .u8)))
  buffer : ∃ c code, h.objects r.arrayBufferConstructor = some c ∧
    c.flavor = .builtin code ∧
    c.base.own (key "prototype") = some (constant.data (.object r.arrayBufferProto))

theorem prototypes (typed : TypedConstructors.Record r h .u8)
    (normal : BufferConstructors.Record r h false access) : Prototypes r h := by
  obtain ⟨c,found,_,tag,_⟩ := typed.constructor
  obtain ⟨b,live,_,kind,_⟩ := normal.constructor.live
  have forward := typed.forward
  have arr := normal.forward
  simp only [own,found,Option.bind_some] at forward
  simp only [own,live,Option.bind_some] at arr
  exact ⟨⟨c,found,tag,forward⟩,⟨b,_,live,kind,arr⟩⟩

theorem Prototypes.entered (p : Prototypes r h) (fn : ObjectId) : Prototypes r (enter h r fn) :=
  ⟨p.array,p.buffer⟩

private theorem survives {j k : ObjectId} {c d : Cell}
    (fresh : h.objects k = none) (live : h.objects j = some c) :
    (h.set k d).objects j = some c := by
  have ne : j ≠ k := by intro eq; subst j; rw [fresh] at live; contradiction
  exact (Heap.get_other _ _ _ _ ne).trans live

theorem Prototypes.extended (p : Prototypes r h) (fresh : h.objects opt = none) (d : Cell) :
    Prototypes r (h.set opt d) := by
  obtain ⟨c,found,tag,fwd⟩ := p.array
  obtain ⟨b,code,live,kind,link⟩ := p.buffer
  exact ⟨⟨c,survives fresh found,tag,fwd⟩,⟨b,code,survives fresh live,kind,link⟩⟩

theorem Prototypes.start (p : Prototypes r h) (fresh : h.objects o = none) :
    Runs dispatch h (beginTypedArray r .u8 (r.typedConstructor .u8))
      (staged h r .u8 o) (.ok ⟨o,.u8⟩) ∧
    Runs dispatch (staged h r .u8 o)
      (getPrototypeFromConstructor r r.arrayBufferConstructor Realm.arrayBufferProto)
      (staged h r .u8 o) (.ok r.arrayBufferProto) := by
  obtain ⟨c,found,tag,fwd⟩ := p.array
  obtain ⟨b,code,live,kind,link⟩ := (p.extended fresh (pending (r.typedProto .u8) .u8)).buffer
  exact ⟨(begin_iff (withoutLength := false)).mpr ⟨_,_,(prototype found tag fwd).mpr ⟨rfl,rfl⟩,fresh,rfl,rfl⟩,
    (prototype live kind link).mpr ⟨rfl,rfl⟩⟩

def requested (h : Heap) (r : Realm) (o buf : ObjectId) :=
  (staged h r .u8 o).set buf (blank r.arrayBufferProto false none)

def Permitted (δ : Dispatch) (h : Heap) (r : Realm) (o buf : ObjectId) (n : Nat) :=
  n < 2^53 ∧ δ.host.canAllocate (requested h r o buf) n false = true

def allocated (h : Heap) (r : Realm) (o buf : ObjectId) (xs : Memory.Bytes) :=
  (finished h r .u8 o buf xs.length).set buf
    (filled r.arrayBufferProto {data := some (.localBytes xs),byteLength := xs.length})

theorem Prototypes.create (p : Prototypes r h) (fresh : h.objects o = none)
    (unused : (staged h r .u8 o).objects buf = none)
    (allow : Permitted dispatch h r o buf n) :
    Runs dispatch h (allocateTypedArray r .u8 (r.typedConstructor .u8) n)
      (finished h r .u8 o buf n) (.ok o) := by
  obtain ⟨start,getter⟩ := p.start (initial := initial) (opts := opts) (host := host) (policy := policy) fresh
  have limits : BufferConstructors.Limits dispatch (staged h r .u8 o) buf r.arrayBufferProto
      (Buffer.Element.u8.size * n) none := by
    rw [show Buffer.Element.u8.size = 1 by rfl,Nat.one_mul]
    exact ⟨allow.1,allow.2,fun _ eq => by contradiction⟩
  have make := BufferConstructors.local_success getter unused limits
  have present : (BufferConstructors.ready (staged h r .u8 o) buf r.arrayBufferProto
      (Buffer.Element.u8.size * n) none).objects o = some (pending (r.typedProto .u8) .u8) := by
    simp only [BufferConstructors.ready,Option.isSome_none,Bool.false_eq_true,ite_false,
      BufferConstructors.staged,Heap.get_other _ _ _ _ (diff unused),staged,Heap.get_set]
  unfold allocateTypedArray
  apply Runs.bind_normal start
  apply Runs.bind_normal (h' := finished h r .u8 o buf n) (a := ())
  · exact Runs.bind_normal make (attach_iff.mpr ⟨_,present,rfl⟩)
  · exact .done

theorem Prototypes.success (p : Prototypes r h) (good : res.syntaxError = false)
    (fresh : h.objects o = none) (unused : (staged h r .u8 o).objects buf = none)
    (allow : Permitted dispatch h r o buf res.bytes.length) :
    Runs dispatch h (allocateResult r res) (allocated h r o buf res.bytes) (.ok (.object o)) := by
  simp only [allocateResult,good,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal (p.create fresh unused allow)
  have object := finished_view h r .u8 o buf res.bytes.length
  have backing := finished_buffer h r .u8 o buf res.bytes.length (diff unused)
  apply Runs.bind_normal (typedSlots (view := fixedTypedArray buf .u8 0 res.bytes.length) object rfl)
  apply Runs.bind_normal (ViewConstructors.hasSlots backing (b := localSlots
    (Buffer.Element.u8.size * res.bytes.length) none) rfl)
  unfold allocated
  have width : Buffer.Element.u8.size * res.bytes.length = res.bytes.length := Nat.one_mul _
  refine .step (.read backing) ?_
  have eq : update (filled r.arrayBufferProto (localSlots (Buffer.Element.u8.size * res.bytes.length) none))
      (localSlots (Buffer.Element.u8.size * res.bytes.length) none) res.bytes =
      filled r.arrayBufferProto {data := some (.localBytes res.bytes),byteLength := res.bytes.length} := by
    rw [width]; rfl
  rw [← eq]
  exact .step (.write backing) .done

theorem Prototypes.refused (p : Prototypes r h) (good : res.syntaxError = false)
    (fresh : h.objects o = none) (unused : (staged h r .u8 o).objects buf = none)
    (no : ¬Permitted dispatch h r o buf res.bytes.length) :
    Runs dispatch h (allocateResult r res) (requested h r o buf) (.error (.fault .rangeError)) := by
  obtain ⟨start,getter⟩ := p.start (initial := initial) (opts := opts) (host := host) (policy := policy) fresh
  have fail := BufferConstructors.local_refused getter unused (n := Buffer.Element.u8.size * res.bytes.length)
    (limit := none) (fun _ eq => by contradiction) (by rw [show Buffer.Element.u8.size = 1 by rfl,Nat.one_mul]; exact no)
  simp only [allocateResult,good,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_abrupt (p := allocateTypedArray r .u8 (r.typedConstructor .u8) res.bytes.length)
  unfold allocateTypedArray
  apply Runs.bind_normal start
  exact Runs.bind_abrupt (Runs.bind_abrupt fail)

theorem Linked.fromHex (link : Linked r h .fromHex fn) (p : Prototypes r h) (recv : Value)
    (good : (Uint8.fromHex s).syntaxError = false) (fresh : h.objects o = none)
    (unused : (staged h r .u8 o).objects buf = none)
    (allow : Permitted dispatch (enter h r fn) r o buf (Uint8.fromHex s).bytes.length) :
    Runs dispatch h (call (.object fn) recv [.string s])
      (allocated h r o buf (Uint8.fromHex s).bytes) (.ok (.object o)) := by
  apply link.succeeds (final := allocated (enter h r fn) r o buf (Uint8.fromHex s).bytes)
  exact (p.entered fn).success good fresh unused allow

theorem Linked.fromBase64 (link : Linked r h .fromBase64 fn) (p : Prototypes r h) (recv : Value)
    (good : (Uint8.fromBase64 s .standard .loose).syntaxError = false)
    (blank : h.objects opt = none) (fresh : (h.set opt defaultObj).objects o = none)
    (unused : (staged (h.set opt defaultObj) r .u8 o).objects buf = none)
    (allow : Permitted dispatch ((enter h r fn).set opt defaultObj) r o buf
      (Uint8.fromBase64 s .standard .loose).bytes.length) :
    Runs dispatch h (call (.object fn) recv [.string s])
      (allocated (h.set opt defaultObj) r o buf (Uint8.fromBase64 s .standard .loose).bytes)
      (.ok (.object o)) := by
  apply link.succeeds (final := allocated ((enter h r fn).set opt defaultObj) r o buf
    (Uint8.fromBase64 s .standard .loose).bytes)
  exact static64 (defaults (id := opt) blank)
    (((p.entered fn).extended (opt := opt) blank defaultObj).success good fresh unused allow)

end Ecma262.Runtime.Uint8Audit
