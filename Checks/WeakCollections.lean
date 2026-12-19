import Ecma262.Runtime.WeakCollections
import Ecma262.Runtime.Laws

namespace Checks.WeakCollections
open Ecma262 Ecma262.Runtime Ecma262.Collections

variable {δ : Dispatch} {h h' : Heap} {o k f : ObjectId} {c c' fn : Cell}
variable {xs ys : MapData} {v : Value}

theorem weak_key_uses_same_value (eligible : Runs δ h (canBeHeldWeakly v) h' (.ok true)) :
    canon v = v := by
  cases v <;> try rfl
  cases eligible

theorem registered_symbol_rejected (present : h.objects o = some c)
    (slot : c.weakMapData = some xs) (s : SymbolId) (e : RegistryEntry)
    (known : h.registry.find? (fun item => item.symbol == s) = some e) :
    Runs δ h (weakMapMethod .set (.object o) [.symbol s,v]) h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  refine .step .registry ?_
  simp only [Program.bind,known]
  exact .done

theorem invalid_weak_map_reads (present : h.objects o = some c)
    (slot : c.weakMapData = some xs) :
    Runs δ h (weakMapMethod .get (.object o) []) h (.ok .undefined) ∧
    Runs δ h (weakMapMethod .delete (.object o) [.null]) h (.ok (.boolean false)) ∧
    Runs δ h (weakMapMethod .has (.object o) [.number .nan]) h (.ok (.boolean false)) := by
  refine ⟨?_,?_,?_⟩ <;> refine .step (.read present) ?_ <;>
    simp only [Program.bind,slot] <;> exact .done

theorem stored_undefined_is_present (present : h.objects o = some c)
    (slot : c.weakMapData = some [none, some (.object k,.undefined)]) :
    Runs δ h (weakMapMethod .getOrInsert (.object o) [.object k,v]) h (.ok .undefined) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot,show argument [.object k,v] 0 = .object k from rfl,
    lookup,canon,Value.canonicalizeKeyedCollectionKey,↓reduceIte]
  exact .done

theorem bad_callback_before_hit (present : h.objects o = some c)
    (slot : c.weakMapData = some [some (.object k,v)]) :
    Runs δ h (weakMapMethod .getOrInsertComputed (.object o) [.object k,.null])
      h (.error (.fault .typeError)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .done

theorem compute_rereads_after_callback (called : Runs δ h (call (.object f) .undefined [.object k])
      h' (.ok v)) (present : h'.objects o = some c') (slot : c'.weakMapData = some ys) :
    Runs δ h (weakMapCompute o (.object k) (.object f))
      (h'.set o {c' with weakMapStorage := some (.load (put (.object k) v ys))}) (.ok v) := by
  obtain ⟨storage,found,rfl⟩ := Option.map_eq_some_iff.mp slot
  apply Runs.bind_normal called
  refine .step (.read present) ?_
  simp only [Program.bind,found]
  exact .step .resolve (.step (.write present) .done)

theorem callback_miss (present : h.objects o = some c)
    (slot : c.weakMapData = some []) (found : h.objects f = some fn)
    (callable : fn.callable = true)
    (called : Runs δ h (call (.object f) .undefined [.object k]) h' (.ok v))
    (after : h'.objects o = some c') (updated : c'.weakMapData = some ys) :
    Runs δ h (weakMapMethod .getOrInsertComputed (.object o) [.object k,.object f])
      (h'.set o {c' with weakMapStorage := some (.load (put (.object k) v ys))}) (.ok v) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  refine .step (.read found) ?_
  simp only [Program.bind,callable]
  exact compute_rereads_after_callback called after updated

theorem callback_abrupt (called : Runs δ h (call (.object f) .undefined [.object k])
      h' (.error e)) :
    Runs δ h (weakMapCompute o (.object k) (.object f)) h' (.error e) :=
  Runs.bind_abrupt called

theorem callback_overwrites_insert (k : ObjectId) (old fresh : Value) (ys : MapData) :
    put (.object k) fresh (none :: some (.object k,old) :: ys) =
      none :: some (.object k,fresh) :: ys := by
  simp [put,canon,Value.canonicalizeKeyedCollectionKey]

theorem new_symbol_after_hole (present : h.objects o = some c)
    (slot : c.weakSetData = some [none]) (s : SymbolId)
    (fresh : h.registry.find? (fun item => item.symbol == s) = none) :
    Runs δ h (weakSetMethod .add (.object o) [.symbol s])
      (h.set o {c with weakSetStorage := some (.load [none,some (.symbol s,())])}) (.ok (.object o)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  refine .step .registry ?_
  simp only [Program.bind,fresh]
  exact .step (.write present) .done

theorem duplicate_add (present : h.objects o = some c) (xs : SetData)
    (slot : c.weakSetData = some (none :: some (.object k,()) :: xs)) :
    Runs δ h (weakSetMethod .add (.object o) [.object k]) h (.ok (.object o)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot,has,show argument [.object k] 0 = .object k from rfl,
    lookup,canon,Value.canonicalizeKeyedCollectionKey,↓reduceIte]
  exact .done

theorem delete_leaves_hole (present : h.objects o = some c) (xs : SetData)
    (slot : c.weakSetData = some (none :: some (.object k,()) :: xs)) :
    Runs δ h (weakSetMethod .delete (.object o) [.object k])
      (h.set o {c with weakSetStorage := some (.load (none :: none :: xs))}) (.ok (.boolean true)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot,show argument [.object k] 0 = .object k from rfl,
    Collections.delete,canon,Value.canonicalizeKeyedCollectionKey,↓reduceIte]
  exact .step (.write present) .done

theorem null_iterable (r : Realm) (ctor proto : ObjectId)
    (inherited : Runs δ h (getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .map))
      h' (.ok proto)) (fresh : h'.objects o = none) :
    Runs δ h (weakMapConstructor r (some ctor) .null)
      (h'.set o {base := Ordinary.create (some proto), weakMapStorage := some (.load [])}) (.ok o) := by
  apply Runs.bind_normal inherited
  exact .step (.alloc fresh) .done

end Checks.WeakCollections
