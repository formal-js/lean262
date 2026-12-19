module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit

/-- Fields needed to track site identities. Registering a new realm
clears only that realm's as yet unused registry. -/
structure Snapshot where
  realms : Nat → Option Realm
  templates : Nat → TemplateSite → Option ObjectId
  objects : ObjectId → Option Cell
  scripts : Nat → Option ScriptRecord
  count : Nat

def snapshot (h : Heap) : Snapshot :=
  ⟨h.realms,h.templates,h.objects,h.scripts,h.dynamicRootCount⟩

structure Extends (a b : Snapshot) : Prop where
  realms : ∀ {id r}, a.realms id = some r → b.realms id = some r
  cached : ∀ {id r site obj}, a.realms id = some r → a.templates id site = some obj →
    b.templates id site = some obj
  live : ∀ {obj cell}, a.objects obj = some cell → ∃ c, b.objects obj = some c
  scripts : ∀ {id script}, a.scripts id = some script → b.scripts id = some script
  count : a.count ≤ b.count

variable {a b c : Snapshot}

theorem Extends.refl (a : Snapshot) : Extends a a :=
  ⟨fun x => x,fun _ x => x,fun x => ⟨_,x⟩,fun x => x,Nat.le_refl _⟩

theorem Extends.trans (l : Extends a b) (r : Extends b c) : Extends a c := by
  refine ⟨fun x => r.realms (l.realms x),fun reg hit => r.cached (l.realms reg) (l.cached reg hit),
    ?_,fun x => r.scripts (l.scripts x),Nat.le_trans l.count r.count⟩
  intro o cell live
  obtain ⟨_,mid⟩ := l.live live
  exact r.live mid

theorem Extends.write (h : Heap) (o : ObjectId) (c : Cell) :
    Extends (snapshot h) (snapshot (h.set o c)) := by
  refine {refl (snapshot h) with live := ?_}
  intro obj cell live
  by_cases eq : obj = o
  · exact ⟨c,by simp [snapshot,Heap.set,eq]⟩
  · exact ⟨cell,by simpa [snapshot,Heap.set,eq] using live⟩

set_option maxHeartbeats 2400000 in
/-- Persistence throughout arbitrary execution, including an abrupt
return from a tag, re-entrant calls and nested asynchronous execution. -/
theorem history {p : Program α} (run : Runs δ h p final out) :
    Extends (snapshot h) (snapshot final) := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Extends (snapshot a) (snapshot b))
    (motive_3 := fun {_} a _ b _ _ _ => Extends (snapshot a) (snapshot b))
    (motive_4 := fun a _ _ _ b _ => Extends (snapshot a) (snapshot b))
    (motive_5 := fun {_} a _ b _ _ => Extends (snapshot a) (snapshot b))
  all_goals try first
    | exact .refl _
    | assumption
    | exact .write _ _ _
    | apply Extends.trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case growBuffer allowed ih => cases allowed <;> exact ih
  case newTemplateRoot h => exact {Extends.refl (snapshot h) with count := Nat.le_succ _}
  case cacheTemplate h realm site obj fresh =>
    refine {Extends.refl (snapshot h) with cached := ?_}
    intro id r t o _ hit
    simp only [snapshot] at hit ⊢
    split
    · next eq => obtain ⟨rfl,rfl⟩ := eq; rw [fresh] at hit; contradiction
    · exact hit
  case registerRealm h r fresh _ =>
    refine {Extends.refl (snapshot h) with realms := ?_,cached := ?_}
    · intro id realm old
      have ne : id ≠ r.identity := by rintro rfl; change h.realms _ = _ at old; rw [fresh] at old; contradiction
      simpa [snapshot,ne] using old
    · intro id realm t o old hit
      have ne : id ≠ r.identity := by rintro rfl; change h.realms _ = _ at old; rw [fresh] at old; contradiction
      simpa [snapshot,ne] using hit
  case newScript h script id fresh =>
    refine {Extends.refl (snapshot h) with scripts := ?_}
    intro i previous old
    have ne : i ≠ id := by rintro rfl; change h.scripts _ = _ at old; rw [fresh] at old; contradiction
    simpa [snapshot,ne] using old

end Ecma262.Runtime.TemplateAudit
