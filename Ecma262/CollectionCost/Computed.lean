module

public import Ecma262.CollectionCost.WeakMethods

@[expose] public section

namespace Ecma262.CollectionCost
open Collections Ecma262.Runtime CollectionKeys
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f : Heap} {o : ObjectId} {c : Cell}
    {out : Outcome Value} {r : Realm}

theorem Counted.computed {s : Counted Value} (found : h.objects o = some c)
    (slot : c.mapData = some s.view) (args : List Value) :
    let k := argument args 0
    let cb := argument args 1
    Runs δ h (ClosureIterators.mapMethod r .getOrInsertComputed (.object o) args) f out ↔
      Runs δ h (do
        unless ← isCallable cb do return ← .raise .typeError
        if let some v := s.read k then return v
        Direct.compute o k cb) f out := by
  dsimp only
  rw [Store.read_eq]
  exact Direct.computed_iff found slot args

theorem Store.computed {s : Store Value} (found : h.objects o = some c)
    (slot : c.weakMapData = some s.view) (args : List Value)
    (eligible : Identity.language h (argument args 0) = true) :
    let k := argument args 0
    let cb := argument args 1
    Runs δ h (weakMapMethod .getOrInsertComputed (.object o) args) f out ↔
      Runs δ h (do
        unless ← isCallable cb do return ← .raise .typeError
        if let some v := s.read k then return v
        weakMapCompute o k cb) f out := by
  dsimp only
  rw [Store.read_eq]
  exact Methods.computed_iff found slot args eligible

/-- Only the new state at callback return is indexed. No condition is
placed on intervening insertions, clears, deletion or nested callbacks. -/
theorem Counted.callback (key cb : Value) :
    Runs δ h (Direct.compute o key cb) f out ↔
      (∃ m v d, ∃ t : Counted Value, Runs δ h (call cb .undefined [canon key]) m (.ok v) ∧
        m.objects o = some d ∧ d.mapData = some t.view ∧
        f = m.set o {d with mapStorage := some (.load (t.put key v).view)} ∧ out = .ok v) ∨
      (∃ m v d, Runs δ h (call cb .undefined [canon key]) m (.ok v) ∧
        m.objects o = some d ∧ d.mapData = none ∧ f = m ∧ out = .error (.fault .typeError)) ∨
      ∃ err, Runs δ h (call cb .undefined [canon key]) f (.error err) ∧ out = .error err := by
  rw [Direct.compute_iff]
  apply or_congr _ Iff.rfl
  simp only [Counted.put,Store.put_eq]
  constructor
  · rintro ⟨m,v,d,xs,run,live,data,finish,answer⟩
    refine ⟨m,v,d,ofEntries xs,run,live,?_⟩
    simpa only [ofEntries,Store.view_ofEntries] using And.intro data (And.intro finish answer)
  · rintro ⟨m,v,d,t,rest⟩
    exact ⟨m,v,d,t.view,rest⟩

theorem Store.callback (key cb : Value) :
    Runs δ h (weakMapCompute o key cb) f out ↔
      (∃ m v d, ∃ t : Store Value, Runs δ h (call cb .undefined [key]) m (.ok v) ∧
        m.objects o = some d ∧ d.weakMapData = some t.view ∧
        f = m.set o (Methods.mapCell d (t.put key v).view) ∧ out = .ok v) ∨
      ∃ err, Runs δ h (call cb .undefined [key]) f (.error err) ∧ out = .error err := by
  rw [Methods.callback_iff]
  apply or_congr _ Iff.rfl
  simp only [Store.put_eq]
  constructor
  · rintro ⟨m,v,d,xs,run,live,data,finish,answer⟩
    refine ⟨m,v,d,ofEntries xs,run,live,?_⟩
    simpa only [view_ofEntries] using And.intro data (And.intro finish answer)
  · rintro ⟨m,v,d,t,rest⟩
    exact ⟨m,v,d,t.view,rest⟩

end Ecma262.CollectionCost
