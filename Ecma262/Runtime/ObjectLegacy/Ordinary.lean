module

public import Ecma262.Runtime.ObjectLegacy.Lookup

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLegacy
open ReferenceRecords OperatorsAudit
open ObjectIntegrity (Standard Gives)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {getter : Bool} {h z : Heap} {c fn : Cell}
    {o f : ObjectId} {k : Key} {out : Outcome Value}

private theorem just {s : Effect α} {x : α} {next : α → Effect β} {res : Outcome β}
    (ok : Gives s h h x) : followed s next h z res ↔ next x h z res := by
  constructor
  · rintro (⟨_,_,go,later⟩|⟨_,bad,rfl⟩)
    · obtain ⟨rfl,eq⟩ := (ok _ _).mp go
      cases eq; exact later
    · cases ((ok _ _).mp bad).2
  · exact fun go => .inl ⟨_,_,(ok _ _).mpr ⟨rfl,rfl⟩,go⟩

theorem ordinary_walk (use : Standard δ o c) (live : h.objects o = some c) :
    Walk δ getter k h o z out ↔
      match c.base.own k with
      | some p => z = h ∧ out = .ok (answer getter p)
      | none => match c.base.prototype with
        | some next => Walk δ getter k h next z out
        | none => z = h ∧ out = .ok .undefined := by
  have read := use.read live (op := .own k) (v := c.base.own k) rfl
  have parent := use.read live (op := .getProto) (v := c.base.prototype) rfl
  constructor
  · intro trace
    cases trace with
    | found own =>
      obtain ⟨rfl,eq⟩ := (read _ _).mp own
      rw [← Except.ok.inj eq]
      exact ⟨rfl,rfl⟩
    | ownError bad => cases ((read _ _).mp bad).2
    | prototypeError absent bad =>
      obtain ⟨rfl,_⟩ := (read _ _).mp absent
      cases ((parent _ _).mp bad).2
    | endOfChain absent last =>
      obtain ⟨rfl,no⟩ := (read _ _).mp absent
      obtain ⟨rfl,eq⟩ := (parent _ _).mp last
      rw [← Except.ok.inj no,← Except.ok.inj eq]
      exact ⟨rfl,rfl⟩
    | next absent edge tail =>
      obtain ⟨rfl,no⟩ := (read _ _).mp absent
      obtain ⟨rfl,eq⟩ := (parent _ _).mp edge
      rw [← Except.ok.inj no,← Except.ok.inj eq]
      exact tail
  · cases here : c.base.own k with
    | some prop =>
      rintro ⟨rfl,rfl⟩
      exact .found ((read _ _).mpr ⟨rfl,congrArg Except.ok here.symm⟩)
    | none =>
      have missing := (read h (.ok none)).mpr ⟨rfl,congrArg Except.ok here.symm⟩
      cases proto : c.base.prototype with
      | none =>
        rintro ⟨rfl,rfl⟩
        exact .endOfChain missing ((parent _ _).mpr ⟨rfl,congrArg Except.ok proto.symm⟩)
      | some next =>
        exact fun tail => .next missing ((parent _ _).mpr ⟨rfl,congrArg Except.ok proto.symm⟩) tail

theorem direct :
    Runs δ h (ObjectProto.legacyLookup r getter (.object o) (keyValue k)) z out ↔
      Walk δ getter k h o z out := by
  change run δ _ _ _ _ ↔ _
  rw [run_lookup,lookup,objectFor,followed_success,normalized,followed_success]

theorem shadow (use : Standard δ o c) (live : h.objects o = some c)
    (found : c.base.own k = some p) (getter : Bool) :
    TemplateAudit.Exact δ h (ObjectProto.legacyLookup r getter (.object o) (keyValue k))
      h (answer getter p) := by
  intro last answer
  rw [direct,ordinary_walk use live,found]

theorem inherit_lookup (use : Standard δ o c) (live : h.objects o = some c)
    (missing : c.base.own k = none) (edge : c.base.prototype = some next) :
    Runs δ h (ObjectProto.legacyLookup r getter (.object o) (keyValue k)) z out ↔
      Runs δ h (ObjectProto.legacyLookup r getter (.object next) (keyValue k)) z out := by
  rw [direct,direct,ordinary_walk use live,missing,edge]

/-- On a chain with no terminating edge and no property, even a
repeated identity is never treated as a null prototype. -/
theorem no_finite_lookup (region : ObjectId → Prop) (start : region o)
    (closed : ∀ obj, region obj → ∃ cell parent, h.objects obj = some cell ∧
      Standard δ obj cell ∧ cell.base.own k = none ∧ cell.base.prototype = some parent ∧
      region parent) :
    ¬ Runs δ h (ObjectProto.legacyLookup r getter (.object o) (keyValue k)) z out := by
  rw [direct]
  intro trace
  induction trace with
  | found own =>
    obtain ⟨_,_,live,use,absent,_⟩ := closed _ start
    have got := ((use.read live (op := .own k) (v := none)
      (by rw [ordinaryBody,absent])) _ _).mp own
    cases got.2
  | ownError bad =>
    obtain ⟨_,_,live,use,absent,_⟩ := closed _ start
    cases ((use.read live (op := .own k) (v := none)
      (by rw [ordinaryBody,absent])) _ _ |>.mp bad).2
  | endOfChain absent last | prototypeError absent last =>
    obtain ⟨_,p,live,use,no,edge,_⟩ := closed _ start
    obtain ⟨rfl,_⟩ := (use.read live (op := .own k) (v := none)
      (by rw [ordinaryBody,no]) _ _).mp absent
    cases ((use.read live (op := .getProto) (v := some p)
      (by rw [ordinaryBody,edge])) _ _ |>.mp last).2
  | next absent parent tail ih =>
    obtain ⟨_,p,live,use,no,edge,member⟩ := closed _ start
    obtain ⟨rfl,_⟩ := (use.read live (op := .own k) (v := none)
      (by rw [ordinaryBody,no]) _ _).mp absent
    obtain ⟨rfl,eq⟩ := (use.read live (op := .getProto) (v := some p)
      (by rw [ordinaryBody,edge]) _ _).mp parent
    cases eq
    exact ih member closed

def allowed (a : Ordinary) (k : Key) :=
  match a.own k with
  | some p => p.configurable
  | none => a.extensible

def other (getter : Bool) : Option Property → Accessor
  | some ⟨.accessor g s,_,_⟩ => if getter then s else g
  | _ => none

def replacement (getter : Bool) (f : ObjectId) (old : Option Property) : Property :=
  let kept := other getter old
  ⟨if getter then .accessor (some f) kept else .accessor kept (some f),true,true⟩

def put (getter : Bool) (f : ObjectId) (k : Key) (c : Cell) : Cell :=
  {c with base := c.base.put k (replacement getter f (c.base.own k))}

theorem validate (getter : Bool) (f : ObjectId) (k : Key) (a : Ordinary) :
    a.defineOwnProperty k (descriptor getter f) =
      if allowed a k then (true,a.put k (replacement getter f (a.own k))) else (false,a) := by
  unfold Ordinary.defineOwnProperty allowed
  cases a.own k with
  | none => cases ext : a.extensible <;> cases getter <;> rfl
  | some p =>
    obtain ⟨fields,en,cfg⟩ := p
    cases fields <;> cases cfg <;> cases getter <;> rfl

theorem ordinary_define (use : Standard δ o c) (live : h.objects o = some c)
    (found : h.objects f = some fn) (yes : fn.callable = true) :
    Runs δ h (ObjectProto.legacyDefine r getter (.object o) (keyValue k) (.object f)) z out ↔
      if allowed c.base k then z = h.set o (put getter f k c) ∧ out = .ok .undefined
      else z = h ∧ out = .error (.fault .typeError) := by
  have cell : Gives (objectSlot f) h h fn := by
    intro last answer
    simp [objectSlot,found]
  change run δ _ _ _ _ ↔ _
  rw [run_define,define,objectFor,followed_success,callable,followed_assoc,just cell]
  simp only [yes,ite_true,followed_success,normalized,ArrayMoves.update,followed_assoc]
  have save := fun z answer => use.selected (z := z) (answer := answer) live
    (op := .defineOwn k (descriptor getter f)) (prog := saveChange o c
      (c.base.defineOwnProperty k (descriptor getter f))) rfl
  simp only [followed,save,ArrayInstances.save_iff live,validate]
  cases ok : allowed c.base k <;> simp [success,ReferenceRecords.failure,put,and_assoc,exists_and_left]

end Ecma262.Runtime.ObjectLegacy
