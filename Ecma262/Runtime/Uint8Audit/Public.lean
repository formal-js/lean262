module

public import Ecma262.Runtime.Uint8Audit.Codec

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Local buffers admit a fixed sequence of bytes between the bounds check
and the final copy. The view length can be fixed or length-tracking. -/
structure Local (h : Heap) (o : ObjectId) where
  c : Cell
  v : TypedArraySlots
  backing : Cell
  b : BufferSlots
  xs : Bytes
  object : h.objects o = some c
  typed : c.typedArray = some v
  u8 : v.element = .u8
  found : h.objects v.buffer = some backing
  slot : backing.buffer = some b
  data : b.data = some (.localBytes xs)
  size : b.byteLength = xs.length
  ok : (localView o v xs).outOfBounds = false

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {δ : Dispatch} {fn o id opt : ObjectId}
  {s : JSString} {result : DecodeResult}

local notation "dispatch" => ecmaDispatch initial opts host policy

def Local.length (a : Local h o) := (localView o a.v a.xs).length
def Local.bytes (a : Local h o) := slice a.v a.xs a.length
def Local.changed (a : Local h o) (xs : Bytes) :=
  update a.backing a.b (replaceBytes a.xs a.v.byteOffset xs)

def Local.entered (a : Local h o) (r : Realm) (fn : ObjectId) : Local (enter h r fn) o :=
  {a with object := a.object, found := a.found}

def Local.withOptions (a : Local h o) (fresh : h.objects opt = none) : Local (h.set opt defaultObj) o :=
  {a with
    object := (Heap.get_other _ _ _ _ (by
      intro eq; subst opt; have := a.object; rw [fresh] at this; contradiction)).trans a.object
    found := (Heap.get_other _ _ _ _ (by
      intro eq; have := a.found; rw [eq,fresh] at this; contradiction)).trans a.found}

theorem Local.valid (a : Local h o) :
    Runs δ h (validateTypedArrayBounds o .sc) h (.ok (localView o a.v a.xs)) :=
  inBounds (witness a.object a.typed a.found a.slot a.data a.size) a.ok

theorem Local.checked (a : Local h o) : Runs δ h (validateUint8Array (.object o)) h (.ok o) :=
  brand a.object a.typed a.u8

theorem Local.get (a : Local h o) : Runs δ h (getUint8ArrayBytes o) h (.ok a.bytes) :=
  local_get a.valid a.found a.slot a.data (fits a.u8 a.ok)

theorem Local.room (a : Local h o) {xs : Bytes} (bound : xs.length ≤ a.length) :
    a.v.byteOffset + xs.length ≤ a.xs.length :=
  Nat.le_trans (Nat.add_le_add_left bound _) (fits a.u8 a.ok)

def returnedCell (r : Realm) (res : DecodeResult) :=
  if res.syntaxError then syntaxCell r else counts r res

def completion (id : ObjectId) (res : DecodeResult) : Outcome Value :=
  if res.syntaxError then .error (.thrown (.object id)) else .ok (.object id)

theorem Local.store (a : Local h o) (fresh : h.objects id = none)
    (bound : result.bytes.length ≤ a.length) :
    ∃ final, Runs dispatch h (storeResult r o result) final (completion id result) ∧
      final.objects id = some (returnedCell r result) ∧
      final.objects a.v.buffer = some (a.changed result.bytes) ∧
      ∀ j, j ≠ a.v.buffer → j ≠ id → final.objects j = h.objects j := by
  cases bad : result.syntaxError with
  | true =>
    simp only [returnedCell,completion,bad,↓reduceIte]
    exact partial_write bad fresh a.object a.typed a.found a.slot a.data (a.room bound)
  | false =>
    simp only [returnedCell,completion,bad,Bool.false_eq_true,↓reduceIte]
    have ne : a.v.buffer ≠ id := by
      intro eq; have := a.found; rw [eq,fresh] at this; contradiction
    obtain ⟨mid,run,stored,frame⟩ := Uint8Audit.stored (δ := dispatch) a.object a.typed
      a.found a.slot a.data (a.room bound)
    have unseen := (frame id ne.symm).trans fresh
    refine ⟨returned mid id r result,finish bad run unseen,Heap.get_set ..,?_,?_⟩
    · simp only [returned,Heap.get_other _ _ _ _ ne]; exact stored
    · intro j diff other
      simp only [returned,Heap.get_other _ _ _ _ other]; exact frame j diff

theorem Linked.returned (link : Linked r h op fn)
    (run : Runs dispatch (enter h r fn) (uint8Method r op recv args) final
      (completion id result)) :
    Runs dispatch h (call (.object fn) recv args) {final with contexts := h.contexts}
      (completion id result) := by
  unfold completion at *
  split at run <;> simp only [*,↓reduceIte]
  · exact link.throws run
  · exact link.succeeds run

theorem Linked.setHex (link : Linked r h .setFromHex fn) (a : Local h o)
    (fresh : h.objects id = none) (bound : (fromHex s a.length).bytes.length ≤ a.length) :
    let decoded := fromHex s a.length
    ∃ f, Runs dispatch h (call (.object fn) (.object o) [.string s]) f (completion id decoded) ∧
      f.objects id = some (returnedCell r decoded) ∧
      f.objects a.v.buffer = some (a.changed decoded.bytes) ∧
      ∀ j, j ≠ a.v.buffer → j ≠ id → f.objects j = h.objects j := by
  intro decoded
  let entry := a.entered r fn
  obtain ⟨final,store,cell,eff,frame⟩ := entry.store (initial := initial)
    (opts := opts) (host := host) (policy := policy) (r := r) (result := decoded) fresh bound
  refine ⟨{final with contexts := h.contexts},?_,cell,eff,frame⟩
  apply link.returned
  exact Uint8Audit.setHex entry.checked entry.valid store

theorem Linked.setBase64 (link : Linked r h .setFromBase64 fn) (a : Local h o)
    (blank : h.objects opt = none) (fresh : h.objects id = none) (ne : id ≠ opt)
    (bound : (fromBase64 s .standard .loose a.length).bytes.length ≤ a.length) :
    let decoded := fromBase64 s .standard .loose a.length
    ∃ f, Runs dispatch h (call (.object fn) (.object o) [.string s]) f (completion id decoded) ∧
      f.objects id = some (returnedCell r decoded) ∧
      f.objects a.v.buffer = some (a.changed decoded.bytes) ∧
      ∀ j, j ≠ a.v.buffer → j ≠ id → j ≠ opt → f.objects j = h.objects j := by
  intro decoded
  let entry := a.entered r fn
  let post := entry.withOptions (opt := opt) blank
  have unused : ((enter h r fn).set opt defaultObj).objects id = none :=
    (Heap.get_other _ _ _ _ ne).trans fresh
  obtain ⟨final,store,cell,eff,frame⟩ := post.store (initial := initial)
    (opts := opts) (host := host) (policy := policy) (r := r) (result := decoded) unused bound
  refine ⟨{final with contexts := h.contexts},?_,cell,eff,
    fun j x y z => (frame j x y).trans (Heap.get_other _ _ _ _ z)⟩
  apply link.returned
  exact set64 entry.checked (defaults (id := opt) blank) post.valid store

theorem Linked.toHex (link : Linked r h .toHex fn) (a : Local h o)
    (valid : (Uint8.toHex a.bytes).length < 2^53) :
    Runs dispatch h (call (.object fn) (.object o) []) h
      (.ok (.string ⟨Uint8.toHex a.bytes,valid⟩)) := by
  apply link.succeeds (final := enter h r fn)
  exact encode_hex (a.entered r fn).checked (a.entered r fn).get valid

theorem Linked.toBase64 (link : Linked r h .toBase64 fn) (a : Local h o)
    (fresh : h.objects opt = none) (valid : (Uint8.toBase64 .standard false a.bytes).length < 2^53) :
    Runs dispatch h (call (.object fn) (.object o) []) (h.set opt defaultObj)
      (.ok (.string ⟨Uint8.toBase64 .standard false a.bytes,valid⟩)) := by
  let entry := a.entered r fn
  let post := entry.withOptions (opt := opt) fresh
  have found := Heap.get_set (enter h r fn) opt defaultObj
  apply link.succeeds (final := (enter h r fn).set opt defaultObj)
  exact encode_base64 entry.checked (opts := .undefined) (r := r) (unpadded := false)
    (.step (.alloc fresh) .done) (default_alphabet (absent found _))
    (padding (absent found _)) post.get valid

end Ecma262.Runtime.Uint8Audit
