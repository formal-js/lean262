module

public import Ecma262.Runtime.TemplateAudit.Build

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar

variable {δ : Dispatch} {r : Realm} {site : TemplateSite} {parts : List TemplatePart}
  {h mid final : Heap} {obj raw : ObjectId} {out : Outcome ObjectId}

/-- Once the implementation's choice of the two fresh identities has
been fixed, GetTemplateObject succeeds with the prescribed arrays. -/
theorem create (arrays : Arrays δ) (empty : h.templates r.identity site = none)
    (bound : parts.length < 2^32) (first : h.objects obj = none)
    (second : h.objects raw = none) (diff : raw ≠ obj) :
    ∃ final, Runs δ h (getTemplateObject r site parts) final (.ok obj) ∧
      Built r parts obj raw final ∧ final.templates = (publish h r site obj).templates ∧
      ∀ j, j ≠ obj → j ≠ raw → final.objects j = h.objects j := by
  obtain ⟨ready,init,frame,built⟩ := build arrays r h diff bound
  refine ⟨publish ready r site obj,(miss empty bound).mpr
    ⟨obj,raw,first,diff,second,.inl ⟨ready,init.run,?_,rfl,rfl⟩⟩,
    ⟨diff,built.cooked,built.original⟩,?_,frame.other⟩
  · rw [frame.templates,empty]
  · simp only [publish,frame.templates]

/-- The converse rules out every abrupt completion and every extraneous
cache write on a miss. The only choices here are the two allocations. -/
theorem created (arrays : Arrays δ) (empty : h.templates r.identity site = none)
    (bound : parts.length < 2^32) (ran : Runs δ h (getTemplateObject r site parts) final out) :
    ∃ template raw, out = .ok template ∧ h.objects template = none ∧ h.objects raw = none ∧
      Built r parts template raw final ∧ final.templates = (publish h r site template).templates ∧
      ∀ j, j ≠ template → j ≠ raw → final.objects j = h.objects j := by
  obtain ⟨o,b,free,ne,fresh,step⟩ := (miss empty bound).mp ran
  obtain ⟨ready,init,frame,built⟩ := build arrays r h ne bound
  rcases step with ⟨_,run,_,rfl,rfl⟩|⟨_,run,_⟩
  · obtain ⟨rfl,_⟩ := (init _ _).mp run
    exact ⟨_,_,rfl,free,fresh,⟨ne,built.cooked,built.original⟩,
      by simp only [publish,frame.templates],frame.other⟩
  · have impossible := ((init _ _).mp run).2
    contradiction

theorem normal (arrays : Arrays δ) (bound : parts.length < 2^32)
    (ran : Runs δ h (getTemplateObject r site parts) final out) :
    ∃ o, out = .ok o ∧ final.templates r.identity site = some o := by
  cases present : h.templates r.identity site with
  | some id =>
    obtain ⟨rfl,rfl⟩ := (hit present).mp ran
    exact ⟨id,rfl,present⟩
  | none =>
    obtain ⟨o,_,rfl,_⟩ := created arrays present bound ran
    exact ⟨o,rfl,(obtained ran).1⟩

theorem other_site (arrays : Arrays δ) (bound : parts.length < 2^32)
    (ran : Runs δ h (getTemplateObject r site parts) final out)
    (diff : realmId ≠ r.identity ∨ other ≠ site) :
    final.templates realmId other = h.templates realmId other := by
  cases present : h.templates r.identity site with
  | some id => exact congrArg (fun h : Heap => h.templates realmId other) ((hit present).mp ran).1
  | none =>
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := created arrays present bound ran
    rw [eq,elsewhere _ _ _ _ diff]

/-- Both identities are kept, including the raw array reachable through
the non-enumerable property. -/
def HasPair (h : Heap) (realmId : Nat) (site : TemplateSite) (obj raw : ObjectId) :=
  h.templates realmId site = some obj ∧ ∃ r ps, r.identity = realmId ∧ Built r ps obj raw h

def Separate (x y u v : ObjectId) := x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v

structure Registry (h : Heap) : Prop where
  complete : ∀ {realmId site obj}, h.templates realmId site = some obj →
    ∃ raw, HasPair h realmId site obj raw
  separate : ∀ {i s x y j t u v}, HasPair h i s x y → HasPair h j t u v →
    i ≠ j ∨ s ≠ t → Separate x y u v

theorem empty_registry (empty : ∀ i t, h.templates i t = none) : Registry h := by
  constructor
  · intro i s obj present; rw [empty] at present; contradiction
  · rintro i s x y j t u v ⟨present,_⟩
    rw [empty] at present
    contradiction

theorem HasPair.raw_unique (a : HasPair h i s obj x) (b : HasPair h i s obj y) : x = y := by
  obtain ⟨_,_,_,_,_,⟨c,live,ok⟩,_⟩ := a
  obtain ⟨_,_,_,_,_,⟨d,other,ok'⟩,_⟩ := b
  rw [live] at other
  cases other
  have eq := (ok.other _ raw_not_length raw_not_index).symm.trans
    (ok'.other _ raw_not_length raw_not_index)
  simpa [data] using eq

theorem HasPair.fresh (a : HasPair h i s obj raw) (fresh : h.objects new = none) :
    obj ≠ new ∧ raw ≠ new := by
  obtain ⟨_,_,_,_,_,⟨_,live,_⟩,⟨_,other,_⟩⟩ := a
  constructor
  · rintro rfl; rw [fresh] at live; contradiction
  · rintro rfl; rw [fresh] at other; contradiction

theorem HasPair.keep (a : HasPair h i s obj raw) (present : final.templates i s = some obj)
    (cooked : final.objects obj = h.objects obj) (original : final.objects raw = h.objects raw) :
    HasPair final i s obj raw := by
  obtain ⟨_,r,ps,eq,ne,⟨c,live,ok⟩,⟨b,other,ok'⟩⟩ := a
  exact ⟨present,r,ps,eq,ne,⟨c,cooked.trans live,ok⟩,⟨b,original.trans other,ok'⟩⟩

/-- Publishing the arrays for an unused key preserves every populated
entry and extends the registry by exactly one disjoint pair. -/
theorem extend (arrays : Arrays δ) (bound : parts.length < 2^32)
    (ran : Runs δ h (getTemplateObject r site parts) final (.ok obj)) (reg : Registry h) :
    Registry final ∧ ∀ {i s x y}, HasPair h i s x y → HasPair final i s x y := by
  cases present : h.templates r.identity site with
  | some id =>
    cases ((hit present).mp ran).1
    exact ⟨reg,fun a => a⟩
  | none =>
    obtain ⟨o,b,eq,first,second,ok,table,other⟩ := created arrays present bound ran
    cases eq
    have new : HasPair final r.identity site obj b :=
      ⟨(obtained ran).1,r,parts,rfl,ok⟩
    have kept {i s x y} (a : HasPair h i s x y) : HasPair final i s x y := by
      obtain ⟨l,u⟩ := a.fresh first
      obtain ⟨m,v⟩ := a.fresh second
      refine a.keep ?_ (other x l m) (other y u v)
      rw [table]
      simp only [publish]
      split
      · next eq => obtain ⟨rfl,rfl⟩ := eq; have seen := a.1; rw [present] at seen; contradiction
      · exact a.1
    have classify {i s x y} (a : HasPair final i s x y) :
        HasPair h i s x y ∨ (i = r.identity ∧ s = site ∧ x = obj ∧ y = b) := by
      have hit := a.1
      rw [table] at hit
      simp only [publish] at hit
      split at hit
      · next eq =>
        obtain ⟨rfl,rfl⟩ := eq
        cases hit
        exact .inr ⟨rfl,rfl,rfl,a.raw_unique new⟩
      · obtain ⟨_,old⟩ := reg.complete hit
        cases a.raw_unique (kept old)
        exact .inl old
    refine ⟨⟨?_,?_⟩,kept⟩
    · intro i s x hit
      rw [table] at hit
      simp only [publish] at hit
      split at hit
      · next eq => obtain ⟨rfl,rfl⟩ := eq; cases hit; exact ⟨_,new⟩
      · obtain ⟨_,old⟩ := reg.complete hit; exact ⟨_,kept old⟩
    · intro i s x y j t u v a d diff
      rcases classify a with old | ⟨rfl,rfl,rfl,rfl⟩ <;>
        rcases classify d with other | ⟨rfl,rfl,rfl,rfl⟩
      · exact reg.separate old other diff
      · exact ⟨(old.fresh first).1,(old.fresh second).1,(old.fresh first).2,(old.fresh second).2⟩
      · exact ⟨(other.fresh first).1.symm,(other.fresh first).2.symm,
          (other.fresh second).1.symm,(other.fresh second).2.symm⟩
      · simp at diff

/-- The two sites can have identical source strings, even the same
syntax path if they belong to different realms. This also covers
prior hits, when the initial registry is already populated. -/
theorem distinct (arrays : Arrays δ) (reg : Registry h)
    (small : parts.length < 2^32) (bound : (more : List TemplatePart).length < 2^32)
    (first : Runs δ h (getTemplateObject r site parts) mid (.ok obj))
    (second : Runs δ mid (getTemplateObject realm other more) final (.ok result))
    (different : r.identity ≠ realm.identity ∨ site ≠ other) :
    ∃ x y, HasPair final r.identity site obj x ∧ HasPair final realm.identity other result y ∧
      Separate obj x result y := by
  obtain ⟨reg',_⟩ := extend arrays small first reg
  obtain ⟨reg'',kept⟩ := extend arrays bound second reg'
  obtain ⟨_,a⟩ := reg'.complete (obtained first).1
  obtain ⟨_,b⟩ := reg''.complete (obtained second).1
  exact ⟨_,_,kept a,b,reg''.separate (kept a) b different⟩

theorem extracted (arrays : Arrays δ)
    (literal : Node) (converted : templateParts literal = some parts)
    (valid : validTemplate literal = true)
    (ran : Runs δ h (LiteralBounds.getTemplateObject r site literal) final out) :
    ∃ o, out = .ok o ∧ final.templates r.identity site = some o := by
  rw [LiteralBounds.getTemplateObject_eq converted] at ran
  apply normal arrays _ ran
  unfold validTemplate at valid
  split at valid
  · exact ((LiteralBounds.early_iff converted).mp valid).1
  · contradiction

end Ecma262.Runtime.TemplateAudit
