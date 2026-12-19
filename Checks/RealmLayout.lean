import Ecma262.Runtime.RealmLayout

namespace Checks.RealmLayout
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem named_intrinsics (p : Policies) :
    Intrinsic.all.map (fun i => (i.get (realm p)).id) = List.range' 1 75 := rfl

theorem all_named_below_allocator (p : Policies) (slot : Slot) :
    (slot.get (realm p)).id < 1000 :=
  Nat.lt_trans (assigned p 0 slot).2 (by decide)

/-- The command-level heap write for an unnamed method cannot clobber
any intrinsic, prototype, global, or other reserved object. -/
theorem allocate_after_layout (δ : Dispatch) (h : Heap) (p : Policies) (base : Nat)
    (cell : Cell) (o : ObjectId) (high : base + 1000 ≤ o.id) (fresh : h.objects o = none) :
    Runs δ h (alloc cell) (h.set o cell) (.ok o) ∧
    ∀ s : Slot, (h.set o cell).objects (s.get (realm p base)) = h.objects (s.get (realm p base)) :=
  ⟨.step (.alloc fresh) .done,fun s => Heap.get_other _ _ _ _ (unnamed_fresh p base s o high)⟩

theorem shifted_globals (p q : Policies) {i j : Nat} (disjoint : i + 129 ≤ j) :
    (realm p i).globalObject ≠ (realm q j).globalObject ∧
    (realm p i).identity ≠ (realm q j).identity ∧
    (realm p i).globalEnv ≠ (realm q j).globalEnv ∧
    ∀ x y : Intrinsic, x.get (realm p i) ≠ y.get (realm q j) := by
  have ne : i ≠ j := by omega
  exact ⟨separate p q disjoint .global .global,ne,fun eq => ne (EnvId.mk.inj eq),
    fun x y => separate p q disjoint (.intrinsic x) (.intrinsic y)⟩

abbrev Row := JSString × SymbolId × JSString

def symbolEntry (row : Row) : RegistryEntry := ⟨row.2.2,row.2.1⟩

/-- This is the opening loop of CreateIntrinsics. -/
def openingLoop (rows : List Row) : Program Unit := do
  for (_,s,description) in rows do Program.issue (.wellKnown ⟨description,s⟩)

def install : List Row → Program Unit
  | [] => .done ()
  | row :: rows => do
    Program.issue (.wellKnown (symbolEntry row))
    install rows

theorem loop_eq (rows : List Row) : openingLoop rows = install rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨name,s,desc⟩ := row
    rw [install,← ih]
    simp only [openingLoop,List.forIn_cons,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
      Program.bind_assoc]
    rfl

def after (h : Heap) : List Row → Heap
  | [] => h
  | row :: rest =>
    after {h.addSymbol row.2.1 (some row.2.2) with wellKnown := symbolEntry row :: h.wellKnown} rest

theorem shared (δ : Dispatch) (h : Heap) (rows : List Row)
    (present : ∀ row ∈ rows, symbolEntry row ∈ h.wellKnown) :
    Runs δ h (install rows) h (.ok ()) := by
  induction rows with
  | nil => exact .done
  | cons row rows ih =>
    rcases row with ⟨name,s,description⟩
    exact .step (.wellKnownShared (present _ (.head _)))
      (ih fun r mem => present r (.tail _ mem))

theorem fresh_install (δ : Dispatch) (h : Heap) (rows : List Row)
    (unique : rows.Pairwise fun a b => a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2)
    (fresh : ∀ row ∈ rows, h.freshSymbol row.2.1 ∧ ∀ e ∈ h.wellKnown, e.key ≠ row.2.2) :
    Runs δ h (install rows) (after h rows) (.ok ()) := by
  induction rows generalizing h with
  | nil => exact .done
  | cons row rows ih =>
    rcases row with ⟨name,s,description⟩
    obtain ⟨first,remaining⟩ := List.pairwise_cons.mp unique
    obtain ⟨free,newKey⟩ := fresh _ (.head _)
    refine .step (.wellKnownNew free newKey) ?_
    apply ih _ remaining
    intro r mem
    obtain ⟨⟨unused,noDesc⟩,keys⟩ := fresh r (.tail _ mem)
    have different : s ≠ r.2.1 := (first r mem).1
    constructor
    · simp [Heap.freshSymbol,Heap.addSymbol,symbolEntry,different.symm,unused,noDesc]
    · intro e entry
      rcases List.mem_cons.mp entry with rfl|prior
      · exact (first r mem).2
      · exact keys e prior

theorem present_after (h : Heap) (rows : List Row) (e : RegistryEntry) :
    e ∈ (after h rows).wellKnown ↔ e ∈ h.wellKnown ∨ e ∈ rows.map symbolEntry := by
  induction rows generalizing h with
  | nil => simp [after]
  | cons row rows ih =>
    rw [after,ih]
    simp only [List.mem_cons,List.map_cons]
    rw [or_assoc,or_left_comm]

def empty : Heap := {objects := fun _ => none, envs := fun _ => none}

theorem two_realms_share_symbols (δ : Dispatch) (p q : Policies) (a b : Nat) :
    let h := after empty (wellKnownSymbols (realm p a))
    Runs δ empty (openingLoop (wellKnownSymbols (realm p a))) h (.ok ()) ∧
    Runs δ h (openingLoop (wellKnownSymbols (realm q b))) h (.ok ()) := by
  intro h
  rw [shared_symbols q p b a,loop_eq]
  constructor
  · apply fresh_install
    · simp only [wellKnownSymbols,realm]
      decide +kernel
    · intro row _
      exact ⟨⟨rfl,rfl⟩,by simp [empty]⟩
  · apply shared
    intro row mem
    exact (present_after _ _ _).mpr (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩))

end Checks.RealmLayout
