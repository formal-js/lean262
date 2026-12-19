module

public import Ecma262.Runtime.RealmStages.Allocation
public import Ecma262.Runtime.Identity

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open RealmLayout RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

abbrev Row := JSString × SymbolId × JSString

def record (row : Row) : RegistryEntry := ⟨row.2.2,row.2.1⟩

def Known (r : Realm) (h : Heap) : Prop :=
  ∀ e ∈ wellKnownSymbols r, record e ∈ h.wellKnown ∧
    h.symbolAllocated e.2.1 = true ∧ h.symbolDescriptions e.2.1 = some e.2.2

variable {δ : Dispatch} {r : Realm} {h f : Heap}

theorem Known.later {p : Program α} (known : Known r h) (run : Runs δ h p f out) :
    Known r f := by
  intro e mem
  obtain ⟨bound,used,desc⟩ := known e mem
  obtain ⟨still,same⟩ := run.history.symbols e.2.1 used
  exact ⟨run.history.known.subset bound,still,same.trans desc⟩

def reserve (rows : List Row) : Program Unit := do
  for (_,s,desc) in rows do Program.issue (.wellKnown ⟨desc,s⟩)

theorem reserve_cons (row : Row) (rows : List Row) :
    reserve (row :: rows) =
      (Program.issue (.wellKnown (record row))).bind (fun _ => reserve rows) := by
  rcases row with ⟨name,s,d⟩
  simp only [reserve,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem share (known : Known r h) : Runs δ h (registerKeys r) h (.ok ()) := by
  suffices ∀ rows, (∀ e ∈ rows, record e ∈ h.wellKnown) → Runs δ h (reserve rows) h (.ok ()) from
    this _ (fun e mem => (known e mem).1)
  intro rows
  induction rows with
  | nil => exact fun _ => .done
  | cons e rows ih =>
    intro all
    rw [reserve_cons]
    exact .step (.wellKnownShared (all e (.head _))) (ih (fun x m => all x (.tail _ m)))

private def Prepared (h : Heap) (rows : List Row) : Prop :=
  (rows.map (fun x => x.2.1)).Nodup ∧ (rows.map (fun x => x.2.2)).Nodup ∧
  ∀ row ∈ rows, h.freshSymbol row.2.1 ∧ ∀ e ∈ h.wellKnown, e.key ≠ row.2.2

private def Keys (h : Heap) :=
  ∀ e ∈ h.wellKnown, h.symbolAllocated e.symbol = true ∧ h.symbolDescriptions e.symbol = some e.key

private theorem reserve_fresh (rows : List Row) (ready : Prepared h rows) (old : Keys h) :
    ∃ f, Runs δ h (reserve rows) f (.ok ()) ∧ f.wellKnown = (rows.map record).reverse ++ h.wellKnown ∧
      Keys f ∧ f.registry = h.registry ∧ f.objects = h.objects ∧
      (∀ s, s ∉ rows.map (fun x => x.2.1) → (f.freshSymbol s ↔ h.freshSymbol s)) := by
  induction rows generalizing h with
  | nil => exact ⟨h,.done,rfl,old,rfl,rfl,fun _ _ => Iff.rfl⟩
  | cons row rows ih =>
    obtain ⟨idList,keyList,unused⟩ := ready
    obtain ⟨outside,distinct⟩ := List.nodup_cons.mp idList
    obtain ⟨different,unique⟩ := List.nodup_cons.mp keyList
    obtain ⟨free,unbound⟩ := unused row (.head _)
    let next := {h.addSymbol row.2.1 (some row.2.2) with wellKnown := record row :: h.wellKnown}
    have preserve (s) (ne : s ≠ row.2.1) : next.freshSymbol s ↔ h.freshSymbol s := by
      simp [next,Heap.freshSymbol,Heap.addSymbol,ne]
    have rest : Prepared next rows := by
      refine ⟨distinct,unique,fun x hx => ?_⟩
      obtain ⟨fresh,before⟩ := unused x (.tail _ hx)
      have ne : x.2.1 ≠ row.2.1 := fun eq => outside (List.mem_map.mpr ⟨x,hx,eq⟩)
      refine ⟨(preserve _ ne).mpr fresh,fun e mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl|past
      · exact fun eq => different (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
      · exact before e past
    have correct : Keys next := by
      intro e mem
      rcases List.mem_cons.mp mem with rfl|past
      · simp [next,Heap.addSymbol,record]
      · obtain ⟨used,desc⟩ := old e past
        have ne : e.symbol ≠ row.2.1 := by intro eq; rw [eq,free.1] at used; contradiction
        simp [next,Heap.addSymbol,ne,used,desc]
    obtain ⟨f,run,all,keys,registry,objects,others⟩ := ih rest correct
    refine ⟨f,?_,?_,keys,registry,objects,?_⟩
    · rw [reserve_cons]
      exact .step (.wellKnownNew (entry := record row) free unbound) run
    · simp only [all,next,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    · intro s absent
      simp only [List.map_cons,List.mem_cons,not_or] at absent
      exact (others s absent.2).trans (preserve s absent.1)

theorem rows (p : Policies) (base : Nat) :
    let w := wellKnownSymbols (realm p base)
    w.length = 15 ∧ (w.map Prod.fst).Nodup ∧ (w.map (fun x => x.2.1)).Nodup ∧
      (w.map (fun x => x.2.2)).Nodup ∧
      ∀ x ∈ w, x.2.2.val = literalUnits "Symbol." ++ x.1.val := by
  intro w
  refine ⟨rfl,?_,?_,?_,?_⟩
  · unfold w wellKnownSymbols
    simp only [List.map_cons,List.map_nil]
    decide +kernel
  · apply List.Pairwise.of_map (S := Ne) SymbolId.id (fun a b ne eq => ne (congrArg SymbolId.id eq))
    rw [List.map_map]
    change ((wellKnownSymbols (realm p base)).map (fun (_,s,_) => s.id)).Nodup
    rw [symbol_ids]
    exact List.nodup_range
  · unfold w wellKnownSymbols
    simp only [List.map_cons,List.map_nil]
    decide +kernel
  · intro x mem
    simp only [w,wellKnownSymbols,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_) <;> subst x <;> rfl

/-- Run the real opening phase from any fresh agent. Later realms,
including ones with different realm layouts, re-use the same identities
without another allocation. Other available Symbol identities stay free. -/
theorem opening (p : Policies) (base : Nat) (empty : h.registry = []) (none : h.wellKnown = [])
    (fresh : ∀ s : SymbolId, s.id < 15 → h.freshSymbol s) :
    let r := realm p base
    ∃ f, Runs δ h (registerKeys r) f (.ok ()) ∧ Known r f ∧ Identity.Valid f ∧
      f.registry = [] ∧ f.objects = h.objects ∧
      (∀ s : SymbolId, 15 ≤ s.id → (f.freshSymbol s ↔ h.freshSymbol s)) ∧
      ∀ (q : Policies) (b : Nat), Runs δ f (registerKeys (realm q b)) f (.ok ()) := by
  intro r
  have bound (x) (hx : x ∈ wellKnownSymbols r) : x.2.1.id < 15 := by
    apply List.mem_range.mp
    rw [←symbol_ids p base]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have ready : Prepared h (wellKnownSymbols r) :=
    ⟨(rows p base).2.2.1,(rows p base).2.2.2.1,
     fun x hx => ⟨fresh _ (bound x hx),by simp [none]⟩⟩
  obtain ⟨f,run,all,keys,reg,objs,others⟩ :=
    reserve_fresh (δ := δ) _ ready (by intro e m; simp [none] at m)
  have zero := reg.trans empty
  have known : Known r f := by
    intro x mem
    have m : record x ∈ f.wellKnown := by
      rw [all]
      exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨x,mem,rfl⟩))
    exact ⟨m,keys _ m⟩
  refine ⟨f,run,known,?_,zero,objs,?_,fun q b => share (r := realm q b) known⟩
  · refine ⟨by simp [zero],by simp [zero],by simp [zero],fun e m => ?_⟩
    exact ⟨(keys e m).1,by simp [Identity.registered,zero]⟩
  · intro s low
    apply others
    intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (Nat.not_lt.mpr low) (bound x hx)

end Ecma262.Runtime.SymbolAudit
