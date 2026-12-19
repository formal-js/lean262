module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime

/-- Parts of runtime state that can only grow, including inside an
abrupt completion, a suspended computation or a nested host operation. -/
structure History where
  registry : List RegistryEntry
  wellKnown : List RegistryEntry
  allocated : SymbolId → Bool
  description : SymbolId → Option JSString
  events : List MemoryEntry
  calls : List GrowthCall
  detachments : ObjectId → Nat

def Heap.history (h : Heap) : History :=
  ⟨h.registry,h.wellKnown,h.symbolAllocated,h.symbolDescriptions,
    h.memoryEvents,h.growthCalls,h.detachments⟩

structure History.Extends (a b : History) : Prop where
  registry : a.registry <+: b.registry
  known : a.wellKnown <:+ b.wellKnown
  symbols : ∀ s, a.allocated s = true →
    b.allocated s = true ∧ b.description s = a.description s
  events : a.events <+: b.events
  calls : a.calls <:+ b.calls
  detachments : ∀ o, a.detachments o ≤ b.detachments o

namespace History.Extends

theorem refl (a : History) : Extends a a :=
  ⟨List.prefix_refl _, List.suffix_refl _, fun _ ok => ⟨ok,rfl⟩,
    List.prefix_refl _, List.suffix_refl _, fun _ => Nat.le_refl _⟩

theorem trans (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  refine ⟨ab.registry.trans bc.registry,ab.known.trans bc.known,?_,
    ab.events.trans bc.events,ab.calls.trans bc.calls,
    fun o => Nat.le_trans (ab.detachments o) (bc.detachments o)⟩
  intro s old
  obtain ⟨middle,desc⟩ := ab.symbols s old
  obtain ⟨new,desc'⟩ := bc.symbols s middle
  exact ⟨new,desc'.trans desc⟩

theorem write (h : Heap) (o : ObjectId) (c : Cell) :
    Extends h.history (h.set o c).history := by
  refine {refl h.history with detachments := ?_}
  intro j
  simp only [Heap.history,Heap.set]
  split <;> omega

theorem fresh (h : Heap) (s : SymbolId) (d : Option JSString) (new : h.freshSymbol s) :
    Extends h.history (h.addSymbol s d).history := by
  refine {refl h.history with symbols := ?_}
  intro i ok
  have ne : i ≠ s := by
    rintro rfl
    exact Bool.noConfusion (new.1.symm.trans ok)
  simp [Heap.history,Heap.addSymbol,ne] at ok ⊢
  exact ok

theorem log (h : Heap) (m : MemoryEntry) :
    Extends h.history {h.history with events := h.memoryEvents ++ [m]} :=
  {refl h.history with events := List.prefix_append _ _}

end History.Extends

set_option maxHeartbeats 2000000 in
theorem Runs.history {p : Program α} (run : Runs δ h p h' out) :
    History.Extends h.history h'.history := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => History.Extends a.history b.history)
    (motive_3 := fun {_} a _ b _ _ _ => History.Extends a.history b.history)
    (motive_4 := fun a _ _ _ b _ => History.Extends a.history b.history)
    (motive_5 := fun {_} a _ b _ _ => History.Extends a.history b.history)
  all_goals try first
    | exact .refl _
    | assumption
    | exact .write _ _ _
    | exact .log _ _
    | apply History.Extends.trans <;> assumption

  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case waiter emit h _ _ => cases emit; exact .refl _; exact .log _ _
  case newSymbol fresh => exact .fresh _ _ _ fresh
  case register h k s fresh _ =>
    exact {History.Extends.fresh h s (some k) fresh with registry := List.prefix_append _ _}
  case wellKnownNew h entry fresh _ =>
    exact {History.Extends.fresh h entry.symbol (some entry.key) fresh with
      known := ⟨[entry],rfl⟩}
  case growBuffer allowed ih =>
    cases allowed with
    | fallback | rangeError => exact ih
    | observed => exact {ih with calls := ih.calls.trans ⟨[_],rfl⟩}

end Ecma262.Runtime
