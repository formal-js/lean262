module

public import Ecma262.Runtime.TemplateAudit.Lookup

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ArrayInstances Invariants

variable {δ : Dispatch} {h mid final : Heap} {o : ObjectId} {c : Cell}
  {k : Key} {d : Descriptor} {n i : Nat}

/-- A deterministic normal result with the complete post-heap. -/
def Exact (δ : Dispatch) (h : Heap) (p : Program α) (final : Heap) (x : α) : Prop :=
  ∀ last out, Runs δ h p last out ↔ last = final ∧ out = .ok x

theorem Exact.done (δ : Dispatch) (h : Heap) (x : α) : Exact δ h (.done x) h x :=
  fun _ _ => done_iff

theorem Exact.run (proof : Exact δ h p final x) : Runs δ h p final (.ok x) :=
  (proof _ _).mpr ⟨rfl,rfl⟩

theorem Exact.bind {p : Program α} {f : α → Program β} (step : Exact δ h p mid x)
    (next : Exact δ mid (f x) final y) : Exact δ h (Program.bind p f) final y := by
  intro last out
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨rfl,rfl⟩ := (step _ _).mp first
    exact (next _ _).mp tail
  · exact fun result => ⟨_,_,step.run,(next _ _).mpr result⟩

theorem Exact.define (step : Exact δ h (invoke o (.defineOwn k d)) final true) :
    Exact δ h (definePropertyOrThrow o k d) final () :=
  Exact.bind step (.done _ _ _)

/-- Dispatch condition only on actual array instances. -/
def Arrays (δ : Dispatch) := ∀ (h : Heap) (o : ObjectId) (c : Cell), arrayObject c →
  ∃ r, UsesArray δ h o c r

theorem ecma (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) : Arrays (ecmaDispatch r opts host policy) :=
  fun h o _ ok => ⟨_,ecma_array r opts host policy h o ok⟩

theorem key_at (δ : Dispatch) (h : Heap) (bound : i < 2^32-1) :
    ∃ k, Ordinary.arrayIndex k = some i ∧ Exact δ h (indexKey i) h k := by
  let choice : NumericText.Choice := fun _ _ => false
  obtain ⟨key,valid⟩ := Index.for_every_array_index choice i bound
  refine ⟨key,(Index.fast_path choice _ _).mpr valid,fun last out => ?_⟩
  rw [Index.index_key_iff choice _ _ _ _ (by omega)]
  refine and_congr_right fun _ => ⟨?_,fun eq => ⟨_,eq,valid.1⟩⟩
  rintro ⟨_,rfl,idx⟩
  rw [Index.integer_unique_key idx valid.1]

def data (v : Value) (e : Bool) : Property := ⟨.data v false,e,false⟩

def rawKey := key "raw"

theorem raw_not_length : rawKey ≠ lengthKey := by decide
theorem raw_not_index : Ordinary.arrayIndex rawKey = none := by decide +kernel

theorem below (arrays : Arrays δ) (found : h.objects o = some c) (ok : arrayObject c)
    (shape : Shape c.base n writable) (idx : Ordinary.arrayIndex k = some i)
    (small : i < n) (valid : Descriptor.validate c.base.extensible d (c.base.own k) = some p) :
    Exact δ h (definePropertyOrThrow o k d)
      (h.set o {c with base := c.base.put k p}) () := by
  obtain ⟨_,use⟩ := arrays h o c ok
  apply Exact.define
  intro last out
  rw [invoked_define found use,define_index found shape idx,
    ite_eq_right (by omega : ¬(i ≥ n ∧ writable = false)),valid]
  simp only [afterIndex,ite_eq_left small]

theorem nonindex (arrays : Arrays δ) (found : h.objects o = some c) (ok : arrayObject c)
    (ne : k ≠ lengthKey) (other : Ordinary.arrayIndex k = none)
    (valid : Descriptor.validate c.base.extensible d (c.base.own k) = some p) :
    Exact δ h (definePropertyOrThrow o k d)
      (h.set o {c with base := c.base.put k p}) () := by
  obtain ⟨_,use⟩ := arrays h o c ok
  apply Exact.define
  intro last out
  rw [invoked_define found use,define_nonindex found ne other]
  simp only [Ordinary.defineOwnProperty,valid,↓reduceIte]

theorem shape_put (shape : Shape a n w) (diff : k ≠ lengthKey)
    (bound : ∀ j, Ordinary.arrayIndex k = some j → j < n) (p : Property) :
    Shape (a.put k p) n w := by
  refine ⟨shape.bound,by simp [Ordinary.put,Ne.symm diff,shape.length],?_⟩
  intro l j idx member
  by_cases same : l = k
  · subst l; exact bound _ idx
  · exact shape.elements _ _ idx (by simpa [Ordinary.put,same] using member)

/-- A frame for writes to the two arrays. Heap.set also updates the
enumeration guards, so no equality of unrelated bookkeeping is assumed. -/
structure Frame (a b : ObjectId) (h final : Heap) : Prop where
  templates : final.templates = h.templates
  other : ∀ i, i ≠ a → i ≠ b → final.objects i = h.objects i

theorem Frame.refl (a b h) : Frame a b h h := ⟨rfl,fun _ _ _ => rfl⟩

theorem Frame.trans (l : Frame a b h mid) (r : Frame a b mid final) : Frame a b h final :=
  ⟨r.templates.trans l.templates,fun i ne diff => (r.other i ne diff).trans (l.other i ne diff)⟩

theorem Frame.left (h : Heap) (a b : ObjectId) (c : Cell) : Frame a b h (h.set a c) :=
  ⟨rfl,fun _ ne _ => Heap.get_other _ _ _ _ ne⟩

theorem Frame.right (h : Heap) (a b : ObjectId) (c : Cell) : Frame a b h (h.set b c) :=
  ⟨rfl,fun _ _ ne => Heap.get_other _ _ _ _ ne⟩

end Ecma262.Runtime.TemplateAudit
