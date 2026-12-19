module

public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.Invariants.Exotic

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open StandardObjects WeakConstructors
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def revoker (r : Realm) (p : ObjectId) : Cell :=
  {base := ((Ordinary.create (some r.functionProto)).put lengthKey
    ⟨.data (.number .zero) false,false,true⟩).put (key "name")
      ⟨.data (.string JSString.empty) false,false,true⟩,
   realm := some r, initialName := some JSString.empty,
   callable := true, flavor := .revoker (some p)}

def empty (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

def first (r : Realm) (p : ObjectId) : Cell :=
  {base := (empty r).base.put (key "proxy") ⟨.data (.object p) true,true,true⟩}

def pair (r : Realm) (p f : ObjectId) : Cell :=
  {base := (first r p).base.put (key "revoke") ⟨.data (.object f) true,true,true⟩}

def publish (h : Heap) (r : Realm) (p f o : ObjectId) :=
  ((h.set o (empty r)).set o (first r p)).set o (pair r p f)

def result (h : Heap) (r : Realm) (t u : ObjectId) (c : Cell) (p f o : ObjectId) : Heap :=
  publish ((h.set p (proxyCell t u c)).set f (revoker r p)) r p f o

structure Fresh (h : Heap) (p f o : ObjectId) : Prop where
  proxy : h.objects p = none
  fn : h.objects f = none
  obj : h.objects o = none
  fp : f ≠ p
  op : o ≠ p
  ofn : o ≠ f

variable {r initial : Realm} {h final : Heap} {δ : Dispatch} {c : Cell}
    {f o t u p fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {args : List Value} {v x y : Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem vacancy {cell : Cell} : (h.set p cell).objects f = none ↔ f ≠ p ∧ h.objects f = none := by
  by_cases same : f = p
  · subst f; simp [Heap.get_set]
  · simp [same,Heap.get_other _ _ _ _ same]

theorem Fresh.slots {pc fc : Cell} : Fresh h p f o ↔
    h.objects p = none ∧ (h.set p pc).objects f = none ∧
    ((h.set p pc).set f fc).objects o = none := by
  simp only [vacancy]
  exact ⟨fun a => ⟨a.proxy,⟨a.fp,a.fn⟩,a.ofn,a.op,a.obj⟩,
    fun ⟨ap,⟨fp,af⟩,ofn,op,ao⟩ => ⟨ap,af,ao,fp,op,ofn⟩⟩

theorem field {k : Key} {b b' : Ordinary} (found : h.objects o = some {base := b})
    (change : b.defineOwnProperty k (dataDescriptor v) = (true,b')) :
    Exact dispatch h (createDataPropertyOrThrow o k v) (h.set o {base := b'}) () := by
  apply Exact.define
  intro last out
  rw [StringInstances.invoke_iff found (p := saveChange o {base := b} (true,b')) (by
    change some (saveChange o {base := b} (b.defineOwnProperty k (dataDescriptor v))) = _
    rw [change]),ArrayInstances.save_iff found]
  rfl

def fields (o p f : ObjectId) : Program Value := do
  createDataPropertyOrThrow o (key "proxy") (.object p)
  createDataPropertyOrThrow o (key "revoke") (.object f)
  return .object o

theorem publish_exact (h : Heap) (r : Realm) (p f o : ObjectId) :
    Exact dispatch (h.set o (empty r)) (fields o p f) (publish h r p f o) (.object o) := by
  have a : Exact dispatch (h.set o (empty r))
      (createDataPropertyOrThrow o (key "proxy") (.object p))
      ((h.set o (empty r)).set o (first r p)) () :=
    field (b := (empty r).base) (Heap.get_set ..) rfl
  have b : Exact dispatch ((h.set o (empty r)).set o (first r p))
      (createDataPropertyOrThrow o (key "revoke") (.object f))
      (publish h r p f o) () :=
    field (b := (first r p).base) (Heap.get_set ..) rfl
  intro last out
  simp only [fields,Bind.bind,exact_bind a,exact_bind b]
  exact ArrayInstances.done_iff

theorem creation :
    Runs dispatch h (proxyRevocable r x y) final (.ok v) ↔
    ∃ t u c p f o, x = .object t ∧ y = .object u ∧ h.objects t = some c ∧ Fresh h p f o ∧
      final = result h r t u c p f o ∧ v = .object o := by
  change Runs _ _ (Program.bind (proxyCreate x y) fun p =>
    Program.bind (alloc (revoker r p)) fun f =>
    Program.bind (alloc (empty r)) fun o => fields o p f) _ _ ↔ _
  constructor
  · intro run
    obtain ⟨_,p,created,tail⟩ := normal run
    obtain ⟨_,_,c,a,b,found,fresh,rfl⟩ := CollectionConstructors.proxy_create.mp created
    obtain ⟨_,f,made,tail⟩ := normal tail
    obtain ⟨unbound,rfl⟩ := Instances.alloc_iff.mp made
    obtain ⟨_,o,object,tail⟩ := normal tail
    obtain ⟨free,rfl⟩ := Instances.alloc_iff.mp object
    obtain ⟨rfl,eq⟩ := (publish_exact _ r p f o _ _).mp tail
    cases eq
    exact ⟨_,_,_,_,_,_,a,b,found,Fresh.slots.mpr ⟨fresh,unbound,free⟩,rfl,rfl⟩
  · rintro ⟨t,u,c,p,f,o,rfl,rfl,found,fresh,rfl,rfl⟩
    obtain ⟨fp,ff,fo⟩ := (Fresh.slots (pc := proxyCell t u c) (fc := revoker r p)).mp fresh
    exact Runs.bind_normal (CollectionConstructors.proxy_create.mpr ⟨_,_,_,rfl,rfl,found,fp,rfl⟩)
      (Runs.bind_normal (Instances.alloc_iff.mpr ⟨ff,rfl⟩)
        (Runs.bind_normal (Instances.alloc_iff.mpr ⟨fo,rfl⟩) (publish_exact _ r p f o).run))

theorem Installed.revocable_iff (installed : Installed r h) :
    Runs dispatch h (invokeValue r (.object r.proxyConstructor) (key "revocable") args)
        final (.ok v) ↔
    ∃ t u c p f o, argument args 0 = .object t ∧ argument args 1 = .object u ∧
      h.objects t = some c ∧ Fresh h p f o ∧ final = result h r t u c p f o ∧ v = .object o := by
  obtain ⟨_,member,_⟩ := installed.revocable
  rw [installed.public_iff member,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,creation]
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,a,b,found,fresh,rfl,rfl⟩,rfl⟩
    exact ⟨_,_,_,_,_,_,a,b,found,⟨fresh.proxy,fresh.fn,fresh.obj,fresh.fp,fresh.op,fresh.ofn⟩,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,_,a,b,found,fresh,rfl,rfl⟩
    exact ⟨_,⟨_,_,_,_,_,_,a,b,found,⟨fresh.proxy,fresh.fn,fresh.obj,fresh.fp,fresh.op,fresh.ofn⟩,
      rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.ProxyAudit
