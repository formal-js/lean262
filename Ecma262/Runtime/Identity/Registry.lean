module

public import Ecma262.Runtime.Identity

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Identity
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

/-- Project the four agent components that determine symbol identity. -/
private def view (h : Heap) : Heap where
  symbolAllocated := h.symbolAllocated
  symbolDescriptions := h.symbolDescriptions
  registry := h.registry
  wellKnown := h.wellKnown
  objects := fun _ => none
  envs := fun _ => none

/-- Allocation, global interning, and initialization of a well-known
name are the only changes possible, including from a host callback. -/
private inductive Changes : Heap → Heap → Prop where
  | refl : Changes h h
  | trans : Changes a b → Changes b c → Changes a c
  | alloc (free : h.freshSymbol s) : Changes h (h.addSymbol s d)
  | intern (free : h.freshSymbol s) (miss : h.registry.find? (fun e => e.key == k) = none) :
      Changes h {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]}
  | known (e : RegistryEntry) (free : h.freshSymbol e.symbol) :
      Changes h {h.addSymbol e.symbol (some e.key) with wellKnown := e :: h.wellKnown}

variable {h f : Heap} {δ : Dispatch} {p : Program α} {out : Outcome α} {s : SymbolId}

private theorem changes (run : Runs δ h p f out) : Changes (view h) (view f) := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Changes (view a) (view b))
    (motive_3 := fun {_} a _ b _ _ _ => Changes (view a) (view b))
    (motive_4 := fun a _ _ _ b _ => Changes (view a) (view b))
    (motive_5 := fun {_} a _ b _ _ => Changes (view a) (view b))
  all_goals try first
    | exact .refl
    | assumption
    | apply Changes.trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case newSymbol h d s free => exact .alloc (h := view h) (d := d) free
  case register h k s free miss => exact .intern (h := view h) (s := s) (k := k) free miss
  case wellKnownNew h e free _ => exact .known (h := view h) e free
  case growBuffer allowed ih => cases allowed <;> exact ih

private theorem unused (free : h.freshSymbol s) (used : h.symbolAllocated i = true) :
    i ≠ s := by rintro rfl; rw [free.1] at used; contradiction

theorem Valid.allocate (ok : Valid h) (free : h.freshSymbol s) (d : Option JSString) :
    Valid (h.addSymbol s d) := by
  refine ⟨fun e mem => ?_,fun e mem => ?_,ok.unique,fun e mem => ?_⟩
  · simp [Heap.addSymbol,ok.allocated e mem]
  · simp [Heap.addSymbol,unused free (ok.allocated e mem),ok.description e mem]
  · exact ⟨by simp [Heap.addSymbol,(ok.privateNames e mem).1],(ok.privateNames e mem).2⟩

theorem Valid.known (ok : Valid h) (e : RegistryEntry) (free : h.freshSymbol e.symbol) :
    Valid {h.addSymbol e.symbol (some e.key) with wellKnown := e :: h.wellKnown} := by
  have add := ok.allocate free (some e.key)
  refine ⟨add.allocated,add.description,add.unique,fun a mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl|old
  · refine ⟨by simp [Heap.addSymbol],?_⟩
    apply List.any_eq_false.mpr
    intro b member
    exact fun eq => unused free (ok.allocated b member) (beq_iff_eq.mp eq)
  · exact add.privateNames a old

private theorem same : Valid (view h) ↔ Valid h :=
  ⟨fun x => ⟨x.allocated,x.description,x.unique,x.privateNames⟩,
    fun x => ⟨x.allocated,x.description,x.unique,x.privateNames⟩⟩

private theorem Changes.valid (proof : Changes h f) (ok : Valid h) : Valid f := by
  induction proof with
  | refl => exact ok
  | trans _ _ left right => exact right (left ok)
  | alloc free => exact ok.allocate free _
  | intern free miss => exact ok.fresh free miss
  | known e free => exact ok.known e free

theorem Valid.preserved (ok : Valid h) (run : Runs δ h p f out) : Valid f :=
  same.mp ((changes run).valid (same.mpr ok))

/-- No two records can appear for the same key, even two equal records. -/
private theorem Changes.distinct (proof : Changes h f) (before : (h.registry.map RegistryEntry.key).Nodup) :
    (f.registry.map RegistryEntry.key).Nodup := by
  induction proof with
  | refl | alloc | known => exact before
  | trans _ _ left right => exact right (left before)
  | intern free miss =>
    simp only [List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨before,by simp,?_⟩
    intro x mem y here eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact List.find?_eq_none.mp miss e he (beq_iff_eq.mpr (eq.trans (List.mem_singleton.mp here)))

theorem no_duplicate_keys (before : (h.registry.map RegistryEntry.key).Nodup)
    (run : Runs δ h p f out) : (f.registry.map RegistryEntry.key).Nodup :=
  (changes run).distinct before

private theorem Changes.stable (proof : Changes h f) (used : h.symbolAllocated s = true) :
    f.symbolAllocated s = true ∧ registered f s = registered h s := by
  induction proof with
  | refl => exact ⟨used,rfl⟩
  | trans _ _ left right =>
    obtain ⟨kept,a⟩ := left used
    obtain ⟨final,b⟩ := right kept
    exact ⟨final,b.trans a⟩
  | alloc | known => exact ⟨by simp [Heap.addSymbol,used],rfl⟩
  | intern fresh _ =>
    exact ⟨by simp [Heap.addSymbol,used],by simp [registered,(unused fresh used).symm]⟩

theorem registered_stable (used : h.symbolAllocated s = true) (run : Runs δ h p f out) :
    registered f s = registered h s := (changes run).stable used |>.2

theorem language_stable (v : Value) (live : ∀ s, v = .symbol s → h.symbolAllocated s = true)
    (run : Runs δ h p f out) : language f v = language h v := by
  cases v <;> try rfl
  case symbol s => rw [language,language,registered_stable (live s rfl) run]

/-- The weak eligibility of any already allocated symbol is constant,
independently of the realm and the outcome of the intervening code. -/
theorem weak_stable (used : h.symbolAllocated s = true) (run : Runs δ h p f out)
    (dispatcher : Dispatch) :
    Runs dispatcher f (canBeHeldWeakly (.symbol s)) f (.ok (language h (.symbol s))) := by
  apply (weak_iff _).mpr
  rw [language,language,registered_stable used run]
  exact ⟨rfl,rfl⟩

theorem registry_from_empty (zero : h.registry = []) (none : h.wellKnown = [])
    (run : Runs δ h p f out) : Valid f ∧ (f.registry.map RegistryEntry.key).Nodup := by
  have ok : Valid h := by constructor <;> simp [zero,none]
  exact ⟨ok.preserved run,no_duplicate_keys (by simp [zero]) run⟩

end Ecma262.Runtime.Identity
