module

public import Ecma262.Runtime.TemplateAudit.Operations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open ArrayInstances Invariants

variable {δ : Dispatch} {h : Heap} {o : ObjectId} {c b : Cell}
  {k : Key} {n : Nat} {w : Bool}

structure Locked (c : Cell) (n : Nat) (w : Bool) : Prop where
  valid : arrayObject c
  shape : Shape c.base n w
  fixed : ∀ k p, k ≠ lengthKey → c.base.own k = some p → ∃ v e, p = data v e

structure Freezing (c b : Cell) : Prop where
  proto : b.base.prototype = c.base.prototype
  nonextensible : b.base.extensible = false
  same : ∀ k, k ≠ lengthKey → b.base.own k = c.base.own k

theorem Freezing.trans (l : Freezing c b) (r : Freezing b d) : Freezing c d :=
  ⟨r.proto.trans l.proto,r.nonextensible,fun k ne => (r.same k ne).trans (l.same k ne)⟩

def lockedData : Descriptor := {configurable := some false,fields := .data none (some false)}

private theorem unchanged (ext : Bool) (v : Value) (e : Bool) :
    Descriptor.validate ext lockedData (some (data v e)) = some (data v e) := by
  simp [Descriptor.validate,lockedData,data,Descriptor.allowed,Descriptor.merge,
    Descriptor.applyFields,Value.sameValue]

theorem lock_fixed (arrays : Arrays δ) (found : h.objects o = some c)
    (ok : Locked c n w) (ne : k ≠ lengthKey) (own : c.base.own k = some (data v e)) :
    Exact δ h (definePropertyOrThrow o k lockedData) (h.set o c) () := by
  have valid : Descriptor.validate c.base.extensible lockedData (c.base.own k) =
      some (data v e) := by rw [own,unchanged]
  have eq : {c with base := c.base.put k (data v e)} = c := by rw [put_same own]
  rw [← eq] -- rewrite just the target cell
  cases idx : Ordinary.arrayIndex k with
  | none => exact nonindex arrays found ok.valid ne idx valid
  | some i =>
    exact below arrays found ok.valid ok.shape idx (ok.shape.elements _ _ idx (by simp [own])) valid

def lockLength (c : Cell) (n : Nat) : Cell :=
  {c with base := c.base.put lengthKey (lengthProp n false)}

theorem lock_size (arrays : Arrays δ) (found : h.objects o = some c) (ok : Locked c n w) :
    Exact δ h (definePropertyOrThrow o lengthKey lockedData) (h.set o (lockLength c n)) () := by
  obtain ⟨r,use⟩ := arrays h o c ok.valid
  apply Exact.define
  intro last out
  rw [invoked_define found use]
  have eq : arrayDefine r o c lengthKey lockedData = arraySetLength r o c lockedData := by
    simp only [arrayDefine,↓reduceIte]
  rw [eq,define_length_only found ok.shape (by intro v x; simp [lockedData])]
  cases w <;> rfl

theorem Locked.after (ok : Locked c n w) : Locked (lockLength c n) n false := by
  have shape := ok.shape.only_length false
  refine ⟨replace ok.valid shape,shape,?_⟩
  intro k p ne own
  exact ok.fixed k p ne (by simpa [lockLength,Ordinary.put,ne] using own)

def lockOne (o : ObjectId) (k : Key) : Program Unit := do
  if let some p ← invoke o (.own k) then
    let d := match p.fields with
      | .data .. => lockedData
      | .accessor .. => {configurable := some false}
    definePropertyOrThrow o k d

def lockKeys (o : ObjectId) (keys : List Key) : Program Bool := do
  for k in keys do
    if let some p ← invoke o (.own k) then
      let d := match p.fields with
        | .data .. => lockedData
        | .accessor .. => {configurable := some false}
      definePropertyOrThrow o k d
  return true

theorem lockKeys_cons (o : ObjectId) (k : Key) (ks : List Key) :
    lockKeys o (k::ks) = Program.bind (lockOne o k) (fun _ => lockKeys o ks) := by
  simp only [lockKeys,lockOne,List.forIn_cons,Bind.bind,Program.bind_assoc]
  congr 1
  funext prop
  cases prop <;> simp only [Program.bind_assoc] <;> rfl

theorem one (arrays : Arrays δ) (found : h.objects o = some c) (ok : Locked c n w)
    (nonext : c.base.extensible = false) (k : Key) :
    ∃ next b x, Exact δ h (lockOne o k) next () ∧ Frame o o h next ∧ next.objects o = some b ∧
      Locked b n x ∧ Freezing c b ∧ (k = lengthKey ∨ w = false → x = false) := by
  obtain ⟨r,use⟩ := arrays h o c ok.valid
  have read : Exact δ h (invoke o (.own k)) h (c.base.own k) := by
    intro last out
    rw [method_iff (p := .done (c.base.own k)) found use rfl]
    exact done_iff
  by_cases eq : k = lengthKey
  · subst k
    refine ⟨_,_,false,?_,Frame.left h o o (lockLength c n),Heap.get_set ..,ok.after,
      ⟨rfl,nonext,?_⟩,fun _ => rfl⟩
    · unfold lockOne
      apply Exact.bind read
      rw [ok.shape.length]
      exact lock_size arrays found ok
    · intro j ne; simp [lockLength,Ordinary.put,ne]
  · have same : Freezing c c := ⟨rfl,nonext,fun _ _ => rfl⟩
    cases own : c.base.own k with
    | none =>
      refine ⟨h,c,w,?_,.refl ..,found,ok,same,fun cond => cond.resolve_left eq⟩
      unfold lockOne
      apply Exact.bind read
      rw [own]
      exact .done _ _ _
    | some p =>
      obtain ⟨v,e,rfl⟩ := ok.fixed _ _ eq own
      refine ⟨_,c,w,?_,Frame.left h o o c,Heap.get_set ..,ok,same,fun cond => cond.resolve_left eq⟩
      unfold lockOne
      apply Exact.bind read
      rw [own]
      exact lock_fixed arrays found ok eq own

theorem keys (arrays : Arrays δ) (found : h.objects o = some c) (ok : Locked c n w)
    (nonext : c.base.extensible = false) (ks : List Key) :
    ∃ next b x, Exact δ h (lockKeys o ks) next true ∧ Frame o o h next ∧ next.objects o = some b ∧
      Locked b n x ∧ Freezing c b ∧ (lengthKey ∈ ks ∨ w = false → x = false) := by
  induction ks generalizing c h w with
  | nil => exact ⟨_,_,_,.done _ _ _,.refl ..,found,ok,⟨rfl,nonext,fun _ _ => rfl⟩,
      fun cond => cond.resolve_left (by simp)⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,step,f,live,locked,fr,bit⟩ := one arrays found ok nonext k
    obtain ⟨_,_,_,rest,g,live',locked',fr',bit'⟩ := ih live locked fr.nonextensible
    rw [lockKeys_cons]
    refine ⟨_,_,_,step.bind rest,f.trans g,live',locked',fr.trans fr',?_⟩
    intro h
    apply bit'
    rcases h with h|h
    · rcases List.mem_cons.mp h with h|h
      · exact .inr (bit (.inl h.symm))
      · exact .inl h
    · exact .inr (bit (.inr h))

/-- The actual SetIntegrityLevel program must return true and the
non-writable length is installed regardless of the order of key traversal. -/
theorem freeze (arrays : Arrays δ) (found : h.objects o = some c) (ok : Locked c n w) :
    ∃ next b, Exact δ h (setIntegrityLevel o .frozen) next true ∧ Frame o o h next ∧
      next.objects o = some b ∧ Locked b n false ∧ Freezing c b := by
  obtain ⟨r,use⟩ := arrays h o c ok.valid
  let down := {c with base := c.base.preventExtensions}
  let mid := h.set o down
  have first : Exact δ h (invoke o .prevent) mid true := by
    intro last out
    rw [method_iff (p := saveChange o c (true,c.base.preventExtensions)) found use rfl]
    exact save_iff found _
  have live : mid.objects o = some down := Heap.get_set ..
  have shape : Shape down.base n w := ⟨ok.shape.bound,ok.shape.length,ok.shape.elements⟩
  have valid : Locked down n w := ⟨replace ok.valid shape,shape,ok.fixed⟩
  obtain ⟨_,dispatch⟩ := arrays mid o down valid.valid
  have query : Exact δ mid (invoke o .ownKeys) mid down.base.ownPropertyKeys := by
    intro last out
    rw [method_iff (p := .done down.base.ownPropertyKeys) live dispatch rfl]
    exact done_iff
  have mem : lengthKey ∈ down.base.ownPropertyKeys :=
    (ordinaryKeysDomain _ _).mpr (by simp [shape.length])
  obtain ⟨_,_,_,run,frame,ready,locked,same,bit⟩ := keys arrays live valid rfl down.base.ownPropertyKeys
  cases bit (.inl mem)
  refine ⟨_,_,?_,(Frame.left h o o down).trans frame,ready,locked,⟨same.proto,same.nonextensible,same.same⟩⟩
  unfold setIntegrityLevel
  apply Exact.bind first
  apply Exact.bind query
  exact run

end Ecma262.Runtime.TemplateAudit
