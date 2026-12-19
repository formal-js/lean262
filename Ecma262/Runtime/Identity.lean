module

public import Ecma262.Runtime.Primitives
public import Ecma262.Runtime.History

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Identity

/-- Specification identity for language values. The identity-bearing
constructors have an abstract name, independent of every mutable field. -/
def specification : Value → Bool
  | .object .. | .symbol .. => true
  | _ => false

def registered (h : Heap) (s : SymbolId) : Bool :=
  h.registry.any fun e => e.symbol == s

/-- A registry symbol can be obtained by spelling its key. Other symbols,
including the well-known ones, have language identity. -/
def language (h : Heap) : Value → Bool
  | .object .. => true
  | .symbol s => !registered h s
  | _ => false

theorem difference (h : Heap) (v : Value) :
    specification v ≠ language h v ↔
      ∃ s key, v = .symbol s ∧ RegistryEntry.mk key s ∈ h.registry := by
  cases v <;> simp [specification,language,registered]
  constructor
  · rintro ⟨⟨k,t⟩,mem,rfl⟩; exact ⟨k.val,k.property,mem⟩
  · rintro ⟨k,bound,mem⟩; exact ⟨_,mem,rfl⟩

theorem distinct_kinds (h : Heap) (a b : Value)
    (different : specification a ≠ specification b ∨ language h a ≠ language h b) :
    a.sameValue b = false := by
  simp only [Value.sameValue,decide_eq_false_iff_not]
  rintro rfl
  simp at different

private def Evidence (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .registry, out => h' = h ∧ out = .ok h.registry
  | _, .newSymbol desc, out =>
      ∃ s, h.freshSymbol s ∧ h' = h.addSymbol s desc ∧ out = .ok s
  | _, .register k, out =>
      ∃ s, h.freshSymbol s ∧
        h' = {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]} ∧ out = .ok s
  | _, _, _ => True

private theorem evidence {cmd : Command α} (ex : Executes δ h cmd h' out) :
    Evidence h h' cmd out := by
  cases ex <;> try exact True.intro
  case registry => exact ⟨rfl,rfl⟩
  case register fresh _ => exact ⟨_,fresh,rfl,rfl⟩
  case newSymbol fresh => exact ⟨_,fresh,rfl,rfl⟩

theorem weak_iff (v : Value) :
    Runs δ h (canBeHeldWeakly v) h' out ↔ h' = h ∧ out = .ok (language h v) := by
  cases v <;> try
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  case symbol s =>
    have eq : ((h.registry.find? fun e => e.symbol == s).map RegistryEntry.key).isNone =
        language h (.symbol s) := by
      apply Bool.eq_iff_iff.mpr
      simp [language,registered,List.find?_eq_none]
    constructor
    · intro run
      cases run with
      | step cmd tail =>
        obtain ⟨rfl,rfl⟩ := evidence cmd
        cases tail
        exact ⟨rfl,congrArg Except.ok eq⟩
    · rintro ⟨rfl,rfl⟩
      rw [← eq]
      exact .step .registry .done

/-- A Registry invariant for the surrounding agent. The two uniqueness
conditions give both directions of the key and symbol correspondence. -/
structure Valid (h : Heap) : Prop where
  allocated : ∀ e ∈ h.registry, h.symbolAllocated e.symbol = true
  description : ∀ e ∈ h.registry, h.symbolDescriptions e.symbol = some e.key
  unique : ∀ e ∈ h.registry, ∀ f ∈ h.registry, e.key = f.key → e.symbol = f.symbol
  privateNames : ∀ e ∈ h.wellKnown, h.symbolAllocated e.symbol = true ∧ registered h e.symbol = false

theorem Valid.reverseKey (v : Valid h) (e : RegistryEntry) (he : e ∈ h.registry)
    (f : RegistryEntry) (hf : f ∈ h.registry) (same : e.symbol = f.symbol) :
    e.key = f.key := by
  have eq := v.description e he
  rw [same,v.description f hf] at eq
  exact (Option.some.inj eq).symm

theorem Valid.fresh (v : Valid h) (fresh : h.freshSymbol s)
    (absent : h.registry.find? (fun e => e.key == k) = none) :
    Valid {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]} := by
  have newName : ∀ e ∈ h.registry, e.key ≠ k := by
    simpa only [beq_iff_eq] using List.find?_eq_none.mp absent
  have old (i : SymbolId) (used : h.symbolAllocated i = true) : i ≠ s := by
    rintro rfl
    exact Bool.noConfusion (fresh.1.symm.trans used)
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with prior | last
    · simp [Heap.addSymbol,v.allocated e prior]
    · obtain rfl := List.mem_singleton.mp last
      simp [Heap.addSymbol]
  · intro e mem
    rcases List.mem_append.mp mem with prior | last
    · simp [Heap.addSymbol,old _ (v.allocated e prior),v.description _ prior]
    · obtain rfl := List.mem_singleton.mp last
      simp [Heap.addSymbol]
  · intro e he f hf eq
    simp only [List.mem_append,List.mem_singleton] at he hf
    rcases he with he|rfl <;> rcases hf with hf|rfl
    · exact v.unique _ he _ hf eq
    · exact False.elim (newName _ he eq)
    · exact False.elim (newName _ hf eq.symm)
    · rfl
  · intro e he
    obtain ⟨al,reg⟩ := v.privateNames e he
    have ne := (old _ al).symm
    simp [Heap.addSymbol,registered,al,ne] at reg ⊢
    exact reg

/-- Inversion of the actual Symbol.for program for an already converted
string. A new key allocates one fresh name and appends exactly one entry. -/
theorem symbolFor_cases (run : Runs δ h (symbolFor r (.string k)) h' out) :
    ∃ s, out = .ok (.symbol s) ∧
    ((h.registry.find? (fun e => e.key == k) = some ⟨k,s⟩ ∧ h' = h) ∨
      (h.registry.find? (fun e => e.key == k) = none ∧ h.freshSymbol s ∧
       h' = {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]})) := by
  cases run with
  | step cmd tail =>
    obtain ⟨rfl,rfl⟩ := evidence cmd
    rename_i start
    cases found : start.registry.find? (fun e => e.key == k) with
    | some e =>
      have key := List.find?_some found
      simp only [beq_iff_eq] at key
      obtain ⟨name,s⟩ := e
      change name = k at key
      subst name
      simp only [Program.bind,found] at tail
      cases tail
      exact ⟨s,rfl,.inl ⟨rfl,rfl⟩⟩
    | none =>
      simp only [Program.bind,found] at tail
      cases tail with
      | step alloc more =>
        obtain ⟨s,free,rfl,rfl⟩ := evidence alloc
        cases more
        exact ⟨s,rfl,.inr ⟨rfl,free,rfl⟩⟩

theorem symbolFor_valid (v : Valid h) (run : Runs δ h (symbolFor r (.string k)) h' out) :
    Valid h' ∧ ∃ s, out = .ok (.symbol s) ∧
      h'.registry.find? (fun e => e.key == k) = some ⟨k,s⟩ ∧
      h'.symbolDescriptions s = some k ∧ language h' (.symbol s) = false := by
  obtain ⟨s,rfl,cases⟩ := symbolFor_cases run
  have ok : Valid h' ∧ h'.registry.find? (fun e => e.key == k) = some ⟨k,s⟩ := by
    rcases cases with ⟨found,rfl⟩|⟨absent,fresh,rfl⟩
    · exact ⟨v,found⟩
    · exact ⟨v.fresh fresh absent,by simp only [List.find?_append,absent]; simp⟩
  have mem := List.mem_of_find?_eq_some ok.2
  refine ⟨ok.1,s,rfl,ok.2,ok.1.description _ mem,?_⟩
  have reg : registered h' s = true := List.any_eq_true.mpr ⟨_,mem,by simp⟩
  simp [language,reg]

/-- Reusing a registry key is stable across arbitrary intervening
computations, even with a different current realm or a throw. -/
theorem symbolFor_later (v : Valid h) (first : Runs δ h (symbolFor r (.string k)) h' out)
    {p : Program α} (later : Runs δ' h' p h'' result) (realm : Realm) (dispatcher : Dispatch) :
    Runs dispatcher h'' (symbolFor realm (.string k)) h'' out ∧
      ∃ s, out = .ok (.symbol s) ∧ h''.symbolDescriptions s = some k ∧
        Runs dispatcher h'' (canBeHeldWeakly (.symbol s)) h'' (.ok false) := by
  obtain ⟨valid,s,rfl,found,desc,_⟩ := symbolFor_valid v first
  have used := valid.allocated _ (List.mem_of_find?_eq_some found)
  have fixed := (later.history.symbols s used).2
  obtain ⟨more,eq⟩ := later.history.registry
  change h'.registry ++ more = h''.registry at eq
  have hit : h''.registry.find? (fun e => e.key == k) = some ⟨k,s⟩ := by
    rw [← eq,List.find?_append,found]; rfl
  refine ⟨symbol_for_reuses _ _ _ _ hit,s,rfl,fixed.trans desc,(weak_iff _).mpr ⟨rfl,?_⟩⟩
  have reg : registered h'' s = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some hit,by simp⟩
  simp [language,reg]

theorem symbol_immutable (used : h.symbolAllocated s = true)
    {p : Program α} (run : Runs δ h p h' out) :
    h'.symbolDescriptions s = h.symbolDescriptions s ∧ ¬h'.freshSymbol s := by
  obtain ⟨still,eq⟩ := run.history.symbols s used
  exact ⟨eq,fun fresh => Bool.noConfusion (still.symm.trans fresh.1)⟩

end Ecma262.Runtime.Identity
