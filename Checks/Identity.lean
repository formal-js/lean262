import Ecma262.Runtime.Identity

namespace Checks.Identity
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Identity

variable {h h' : Heap} {δ : Dispatch}

theorem empty (a : h.registry = []) (b : h.wellKnown = []) : Valid h := by
  constructor <;> simp [a,b]

theorem name_collision (r : Realm) (s t : SymbolId) (k : JSString)
    (registeredName : h.registry.find? (fun e => e.key == k) = some ⟨k,s⟩)
    (fresh : h.freshSymbol t) (v : Valid h) :
    let next := h.addSymbol t (some k)
    Runs δ h (symbolConstructor r (.string k)) next (.ok (.symbol t)) ∧
    Runs δ next (symbolFor r (.string k)) next (.ok (.symbol s)) ∧
    next.symbolDescriptions s = next.symbolDescriptions t ∧
    Value.sameValue (.symbol s) (.symbol t) = false ∧
    Runs δ next (canBeHeldWeakly (.symbol s)) next (.ok false) ∧
    Runs δ next (canBeHeldWeakly (.symbol t)) next (.ok true) := by
  intro next
  have mem := List.mem_of_find?_eq_some registeredName
  have used := v.allocated _ mem
  have ne : s ≠ t := by rintro rfl; exact Bool.noConfusion (fresh.1.symm.trans used)
  have known : registered next s = true := List.any_eq_true.mpr ⟨_,mem,by simp⟩
  have absent : registered next t = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨e,he,eq⟩ := List.any_eq_true.mp found
    have al : h.symbolAllocated e.symbol = true := v.allocated _ he
    rw [beq_iff_eq.mp eq,fresh.1] at al
    contradiction
  refine ⟨.step (.newSymbol fresh) .done,symbol_for_reuses r next s k registeredName,
    ?_,?_,(weak_iff _).mpr ⟨rfl,?_⟩,(weak_iff _).mpr ⟨rfl,?_⟩⟩
  · have desc : h.symbolDescriptions s = some k := v.description _ mem
    simp [next,Heap.addSymbol,ne,desc]
  · simp [Value.sameValue,ne]
  · simp [language,known]
  · simp [language,absent]

theorem well_known (valid : Valid h) (e : RegistryEntry) (present : e ∈ h.wellKnown) :
    Runs δ h (canBeHeldWeakly (.symbol e.symbol)) h (.ok true) := by
  apply (weak_iff _).mpr
  simp [language,(valid.privateNames e present).2]

theorem retained (p : Program α) (later : Runs δ h p h' result)
    (allocated : h.symbolAllocated s = true) (absent : h.symbolDescriptions s = none) :
    h'.symbolDescriptions s = none ∧ ¬h'.freshSymbol s := by
  obtain ⟨same,used⟩ := symbol_immutable allocated later
  exact ⟨same.trans absent,used⟩

end Checks.Identity
