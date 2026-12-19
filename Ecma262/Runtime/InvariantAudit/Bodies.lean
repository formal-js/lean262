module

public import Ecma262.Runtime.InvariantAudit.Model

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

theorem Cert.invoke {Q : Heap → Outcome α → Prop} {i : ObjectId} {m : Method β}
    {next : Outcome β → Program α} (ok : Region P h) (mem : P i) (safe : valid m) (scope : Local P m)
    (rest : ∀ t, h.objects i = some t → ∀ h' x, Change P h h' → Answer h h' i t m x →
      Cert P Q h' (next (.ok x))) : Cert P Q h (.step (.invoke i m) next) := by
  refine .step ⟨ok,mem,safe,scope⟩ ?_
  rintro h' _ ⟨t,live,move,x,rfl,ans⟩
  exact rest _ live _ x move ans

theorem Cert.own {Q : Heap → Outcome α → Prop} {next : Outcome (Option Property) → Program α}
    (ok : Region P h) (mem : P o) (live : h.objects o = some c) (k : Key)
    (rest : Cert P Q h (next (.ok (c.base.own k)))) : Cert P Q h (.step (.invoke o (.own k)) next) := by
  refine Cert.invoke ok mem ?_ ?_ ?_ <;> try exact True.intro
  rintro t f h' x _ ⟨rfl,rfl⟩
  rw [live] at f
  cases f
  exact rest

theorem Cert.proto {Q : Heap → Outcome α → Prop} {next : Outcome (Option ObjectId) → Program α}
    (ok : Region P h) (mem : P o) (live : h.objects o = some c)
    (rest : Cert P Q h (next (.ok c.base.prototype))) : Cert P Q h (.step (.invoke o .getProto) next) := by
  refine Cert.invoke ok mem ?_ ?_ ?_ <;> try exact True.intro
  rintro t f h' x _ ⟨rfl,rfl⟩
  rw [live] at f
  cases f
  exact rest

theorem Cert.write {Q : Heap → Outcome α → Prop} {next : Outcome Unit → Program α}
    (rest : Cert P Q (h.set o c) (next (.ok ()))) : Cert P Q h (.step (.write o c) next) := by
  refine .step True.intro ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact rest

theorem cert_save {m : Method Bool} (ok : Region P h) (mem : P o) (live : h.objects o = some c)
    (change : Bool × Ordinary) (neat : Clean change.2) (pres : Preserves c.base change.2)
    (route : Route P change.2.prototype) (ans : ∀ h', Answer h h' o c m change.1) :
    Cert P (Result P h o c m) h (saveChange o c change) := by
  obtain ⟨yes,b⟩ := change
  cases yes
  · exact .done ⟨.refl ok,_,rfl,ans _⟩
  exact .write (.done ⟨.write ok mem route live neat pres,_,rfl,ans _⟩)

theorem cert_prevent (ok : Region P h) (mem : P o) (live : h.objects o = some c) :
    Cert P (Result P h o c .prevent) h (saveChange o c (true,c.base.preventExtensions)) := by
  refine .write (.done ⟨.write ok mem (ok _ _ live mem).2.2 live (ok _ _ live mem).2.1 (preserves_prevent _),true,rfl,rfl,?_⟩)
  exact ⟨{c with base := c.base.preventExtensions},by simp [Heap.set],rfl⟩

theorem cert_has (ok : Region P h) (mem : P o) (live : h.objects o = some c) (k : Key) :
    Cert P (Result P h o c (.has k)) h (ordinaryHas o k) := by
  apply Cert.own ok mem live k
  dsimp [ordinaryHas,hasOwnProperty,invoke,Program.bind,Program.issue]
  cases e : c.base.own k with
  | some p => exact .done ⟨.refl ok,true,rfl,fun _ _ => rfl⟩
  | none =>
    apply Cert.proto ok mem live
    cases route : c.base.prototype with
    | none => exact .done ⟨.refl ok,false,rfl,by simp [Answer,e]⟩
    | some parent =>
      have parentOK : P parent := by have a := (ok _ _ live mem).2.2; rw [route] at a;exact a
      refine Cert.invoke ok parentOK ?_ ?_ ?_ <;> try exact True.intro
      exact fun _ _ _ x move _ => .done ⟨move,x,rfl,by simp [Answer,e]⟩

theorem cert_get (ok : Region P h) (mem : P o) (live : h.objects o = some c) (k : Key) (recv : Value) :
    Cert P (Result P h o c (.get k recv)) h (ordinaryGet o k recv) := by
  apply Cert.own ok mem live k
  dsimp [ordinaryGet,invoke,Program.bind,Program.issue]
  cases e : c.base.own k with
  | some prop =>
    obtain ⟨fields,enumerable,configurable⟩ := prop
    cases fields with
    | data value w => exact .done ⟨.refl ok,value,rfl,by simp [Answer,e]⟩
    | accessor g s =>
      have clean := (ok _ _ live mem).2.1 _ _ e
      obtain ⟨rfl,rfl⟩ := (show g = none ∧ s = none from clean)
      exact .done ⟨.refl ok,.undefined,rfl,by simp [Answer,e]⟩
  | none =>
    apply Cert.proto ok mem live
    cases route : c.base.prototype with
    | none => exact .done ⟨.refl ok,.undefined,rfl,by simp [Answer,e]⟩
    | some parent =>
      have parentOK : P parent := by have a := (ok _ _ live mem).2.2; rw [route] at a;exact a
      refine Cert.invoke ok parentOK ?_ ?_ ?_ <;> try exact True.intro
      exact fun _ _ _ x move _ => .done ⟨move,x,rfl,by simp [Answer,e]⟩

private def writable (c : Cell) (k : Key) : Prop :=
  ∀ p, c.base.own k = some p → ∃ x, p.fields = .data x true

private theorem can_set {v recv : Value} (w : writable c k) (move : Change P h h') (x : Bool) :
    Result P h o c (.set k v recv) h' (.ok x) := by
  refine ⟨move,x,rfl,?_⟩
  intro p e
  obtain ⟨v,eq⟩ := w _ e
  rw [eq]
  trivial

private theorem set_receiver (ok : Region P h) (v recv : Value) (recvOK : Receiver P recv) (w : writable c k) :
    Cert P (Result P h o c (.set k v recv)) h
      (ordinarySetWithOwnDescriptor o k v recv (some ⟨.data .undefined true,true,true⟩)) := by
  cases recv <;> try exact .done (can_set w (.refl ok) false)
  rename_i target
  refine Cert.invoke ok (show P target from recvOK) ?_ ?_ ?_ <;> try exact True.intro
  rintro u _ _ _ _ ⟨rfl,rfl⟩
  dsimp [ordinarySetWithOwnDescriptor,invoke,Program.bind,Program.issue]
  cases u.base.own k with
  | none =>
    refine Cert.invoke ok (show P target from recvOK) ?_ ?_ ?_ <;> try exact True.intro
    exact fun _ _ _ y move _ => .done (can_set w move y)
  | some p =>
    obtain ⟨fields,enumerable,configurable⟩ := p
    cases fields with
    | accessor => exact .done (can_set w (.refl ok) false)
    | data value bit =>
      cases bit
      · exact .done (can_set w (.refl ok) false)
      refine Cert.invoke ok (show P target from recvOK) ?_ ?_ ?_ <;> try exact True.intro
      exact fun _ _ _ y move _ => .done (can_set w move y)

theorem cert_set (ok : Region P h) (mem : P o) (live : h.objects o = some c) (k : Key) (v recv : Value) (recvOK : Receiver P recv) :
    Cert P (Result P h o c (.set k v recv)) h (ordinarySet o k v recv) := by
  apply Cert.own ok mem live k
  dsimp [ordinarySet,invoke,Program.bind,Program.issue]
  cases e : c.base.own k with
  | none =>
    have w : writable c k := by simp [writable,e]
    apply Cert.proto ok mem live
    dsimp [ordinarySetWithOwnDescriptor,invoke,Program.bind,Program.issue]
    cases route : c.base.prototype with
    | none => exact set_receiver ok v recv recvOK w
    | some parent =>
      have parentOK : P parent := by have a := (ok _ _ live mem).2.2; rw [route] at a;exact a
      refine Cert.invoke ok parentOK ?_ ?_ ?_ <;> try exact True.intro
      · exact recvOK
      exact fun _ _ _ y move _ => .done (can_set w move y)
  | some prop =>
    obtain ⟨fields,enumerable,configurable⟩ := prop
    cases fields with
    | accessor g s =>
      have clean := (ok _ _ live mem).2.1 _ _ e
      obtain ⟨rfl,rfl⟩ := (show g = none ∧ s = none from clean)
      exact .done ⟨.refl ok,false,rfl,by simp [Answer,e]⟩
    | data value bit =>
      cases bit
      · exact .done ⟨.refl ok,false,rfl,by simp [Answer,e]⟩
      exact set_receiver ok v recv recvOK (by simp [writable,e])

theorem cert_cycle (ok : Region P h) (mem : P o) (live : h.objects o = some c) (target : ObjectId) :
    Cert P (Result P h o c (.protoCycle target)) h (protoCycle o c target) := by
  simp only [protoCycle,(ok _ _ live mem).1.flavor]
  split
  · exact .done ⟨.refl ok,true,rfl,rfl⟩
  cases route : c.base.prototype with
  | none => exact .done ⟨.refl ok,false,rfl,rfl⟩
  | some parent =>
    have parentOK : P parent := by have a := (ok _ _ live mem).2.2; rw [route] at a;exact a
    refine Cert.invoke ok parentOK ?_ ?_ ?_ <;> try exact True.intro
    exact fun _ _ _ y move same => .done ⟨move,y,rfl,same⟩

theorem cert_proto (ok : Region P h) (mem : P o) (live : h.objects o = some c) (p : Option ObjectId) (link : Route P p) :
    Cert P (Result P h o c (.setProto p)) h (ordinarySetPrototypeOf o c p) := by
  unfold ordinarySetPrototypeOf
  split
  next same => exact .done ⟨.refl ok,true,rfl,fun _ _ => same⟩
  split
  · exact .done ⟨.refl ok,false,rfl,by simp [Answer]⟩
  next ext =>
    have open_ : c.base.extensible = true := by simpa using ext
    have change := Change.write ok mem link live (b := {c.base with prototype := p})
      (ok _ _ live mem).2.1 (preserves_proto _ _ (.inl open_))
    cases p
    · exact .write (.done ⟨change,true,rfl,by simp [Answer,open_]⟩)
    refine Cert.invoke ok ?_ ?_ ?_ ?_ <;> try exact True.intro
    · exact link
    intro _ _ _ y _ same
    change _ = h at same
    subst_vars
    cases y
    · exact .write (.done ⟨change,true,rfl,by simp [Answer,open_]⟩)
    exact .done ⟨.refl ok,false,rfl,by simp [Answer]⟩

theorem cert_body (ok : Region P h) (mem : P o) (live : h.objects o = some c)
    {m : Method α} (safe : valid m) (scope : Local P m) {p : Program α} (body : ordinaryBody o c m = some p) :
    Cert P (Result P h o c m) h p := by
  cases m <;> simp only [ordinaryBody,Option.some.injEq] at body <;>
    first | contradiction | subst p
  case getProto => exact .done ⟨.refl ok,_,rfl,rfl,rfl⟩
  case setProto => exact cert_proto ok mem live _ scope
  case extensible => exact .done ⟨.refl ok,_,rfl,rfl,rfl⟩
  case prevent => exact cert_prevent ok mem live
  case own => exact .done ⟨.refl ok,_,rfl,rfl,rfl⟩
  case defineOwn =>
    refine cert_save ok mem live _ (clean_define (ok _ _ live mem).2.1 safe _) (preserves_define ..) ?_ (fun _ => rfl)
    unfold Ordinary.defineOwnProperty;split <;> exact (ok _ _ live mem).2.2
  case has => exact cert_has ok mem live _
  case get => exact cert_get ok mem live _ _
  case set => exact cert_set ok mem live _ _ _ scope
  case delete =>
    refine cert_save ok mem live _ (clean_delete (ok _ _ live mem).2.1 _) (preserves_delete ..) ?_ (fun _ => rfl)
    unfold Ordinary.delete;split <;> first | exact (ok _ _ live mem).2.2 | (split <;> exact (ok _ _ live mem).2.2)
  case ownKeys => exact .done ⟨.refl ok,_,rfl,rfl,rfl⟩
  case isArray => exact .done ⟨.refl ok,_,rfl,rfl⟩
  case protoCycle => exact cert_cycle ok mem live _

end Ecma262.Runtime.InvariantAudit
