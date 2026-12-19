module

public import Ecma262.Runtime.ObjectLegacy.Public
public import Ecma262.Runtime.ObjectLegacy.Ordinary

@[expose] public section

namespace Ecma262.Runtime.ObjectLegacy
open ReferenceRecords Conformance OptionalFeatures
open ObjectIntegrity (Standard)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {δ : Dispatch} {r : Realm} {h z : Heap} {recv : Value} {tail : List Value}
  {p : Profile} {api : Option LocaleAPI} {f o : ObjectId} {fn c : Cell}
  {getter : Bool} {k : Key}

theorem read_back (use : Standard δ o c) (live : h.objects o = some c)
    (found : h.objects f = some fn) (yes : fn.callable = true) (pass : allowed c.base k = true)
    (getter : Bool) (r : Realm) :
    let final := h.set o (put getter f k c)
    Exact δ h (ObjectProto.legacyDefine r getter (.object o) (keyValue k) (.object f))
      final .undefined ∧
    Exact δ final (ObjectProto.legacyLookup r getter (.object o) (keyValue k))
      final (.object f) ∧
    Exact δ final (ObjectProto.legacyLookup r (!getter) (.object o) (keyValue k))
      final (accessorValue (other getter (c.base.own k))) := by
  intro final
  have changed : Standard δ o (put getter f k c) := use.also _
  have after : final.objects o = some (put getter f k c) := Heap.get_set ..
  have own : (put getter f k c).base.own k = some (replacement getter f (c.base.own k)) := by
    simp [put,Ordinary.put]
  refine ⟨?_,?_,?_⟩
  · intro last out
    rw [ordinary_define use live found yes,pass,ite_eq_left rfl]
  · cases getter <;> exact shadow changed after own _
  · cases getter <;> exact shadow changed after own _

/-- Callability is settled before any effect of key conversion, even
when the receiver is a primitive needing a fresh wrapper. -/
theorem non_callable {v fn name : Value} {m : Heap}
    (box : objectFor r v h m (.ok o)) (no : slot Cell.callable fn m m (.ok false)) :
    Runs δ h (ObjectProto.legacyDefine r getter v name fn) m (.error (.fault .typeError)) := by
  change run δ _ _ _ _
  rw [run_define,define_error]
  exact .inr ⟨_,_,box,.inl ⟨rfl,rfl,no⟩⟩

theorem public_define (sem : preservesSemantics p δ api) (ins : ObjectPublic.Installed p.realm h)
    (ok : OptionalProperties p h) (on : enabled p .accessors = true)
    (use : Standard δ o c) (live : h.objects o = some c)
    (found : h.objects f = some fn) (yes : fn.callable = true) (pass : allowed c.base k = true)
    (getter : Bool) (tail : List Value) :
    Exact δ h (ObjectPublic.publicCall p.realm (Action.define getter).op
      (.object o) (keyValue k :: .object f :: tail))
      (h.set o (put getter f k c)) .undefined := by
  obtain ⟨id,_,_,pub⟩ := installed sem ins ok on (.define getter)
  let m := WeakConstructors.enter h p.realm id
  have entry := (read_back (h := m) use live found yes pass getter p.realm).1
  have complete : ∀ final out, define δ p.realm getter (.object o) (keyValue k) (.object f)
      m final out ↔ final = m.set o (put getter f k c) ∧ out = .ok .undefined := by
    intro final out
    rw [← run_define]
    exact entry _ _
  intro last out
  rw [pub]
  change ArrayPublic.observe p.realm id (define δ p.realm getter (.object o) (keyValue k)
    (.object f)) h last out ↔ _
  unfold m at complete
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,complete,Except.ok.injEq]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,complete]

theorem public_found (sem : preservesSemantics p δ api) (ins : ObjectPublic.Installed p.realm h)
    (ok : OptionalProperties p h) (on : enabled p .accessors = true)
    (use : Standard δ o c) (live : h.objects o = some c) (prop : c.base.own k = some d)
    (getter : Bool) (tail : List Value) :
    Exact δ h (ObjectPublic.publicCall p.realm (Action.lookup getter).op
      (.object o) (keyValue k :: tail)) h (answer getter d) := by
  obtain ⟨id,_,_,pub⟩ := installed sem ins ok on (.lookup getter)
  let m := WeakConstructors.enter h p.realm id
  have complete : ∀ final out, lookup δ p.realm getter (.object o) (keyValue k)
      m final out ↔ final = m ∧ out = .ok (answer getter d) := by
    intro final out
    rw [← run_lookup]
    exact shadow use (h := m) live prop getter _ _
  intro last out
  rw [pub]
  change ArrayPublic.observe p.realm id (lookup δ p.realm getter (.object o) (keyValue k))
    h last out ↔ _
  unfold m at complete
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,complete,Except.ok.injEq]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,complete]

end Ecma262.Runtime.ObjectLegacy
