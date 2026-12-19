module

public import Ecma262.Runtime.SymbolAudit.Known
public import Ecma262.Runtime.EnvironmentRecords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

structure Consistent (entries : List RegistryEntry) (used : SymbolId → Bool)
    (descriptions : SymbolId → Option JSString) : Prop where
  unique : (entries.map RegistryEntry.key).Nodup
  stored : ∀ e ∈ entries, used e.symbol = true ∧ descriptions e.symbol = some e.key

abbrev Sound (h : Heap) := Consistent h.wellKnown h.symbolAllocated h.symbolDescriptions

variable {r t : Realm} {h f : Heap} {δ : Dispatch}

theorem empty (none : h.wellKnown = []) : Sound h := by
  constructor <;> simp [none]

theorem added {s : SymbolId} (unused : h.freshSymbol s) (d : Option JSString)
    (before : Sound h) : Sound (h.addSymbol s d) := by
  refine ⟨before.unique,fun e mem => ?_⟩
  obtain ⟨used,desc⟩ := before.stored e mem
  have ne : e.symbol ≠ s := by intro eq; rw [eq,unused.1] at used; contradiction
  simp [Heap.addSymbol,ne,used,desc]

private theorem newName (e : RegistryEntry) (fresh : h.freshSymbol e.symbol)
    (unique : ∀ a ∈ h.wellKnown, a.key ≠ e.key) (before : Sound h) :
    Sound {h.addSymbol e.symbol (some e.key) with wellKnown := e :: h.wellKnown} := by
  constructor
  · rw [List.map_cons,List.nodup_cons]
    exact ⟨fun mem => by obtain ⟨a,m,eq⟩ := List.mem_map.mp mem; exact unique a m eq,
      before.unique⟩
  · intro a m
    rcases List.mem_cons.mp m with rfl|old
    · simp [Heap.addSymbol]
    · exact (added fresh _ before).stored _ old

private def Keeps (h f : Heap) := Sound h → Sound f

private theorem chain {a b c : Heap} (first : Keeps a b)
    (second : Keeps b c) : Keeps a c :=
  fun initial => second (first initial)

/-- No program, including user callbacks and host code, can substitute
a new identity for a well-known symbol, or change its description. -/
theorem preserved {p : Program α} (run : Runs δ h p f out) : Sound h → Sound f := by
  change Keeps h f
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Keeps a b)
    (motive_3 := fun {_} a _ b _ _ _ => Keeps a b)
    (motive_4 := fun a _ _ _ b _ => Keeps a b)
    (motive_5 := fun {_} a _ b _ _ => Keeps a b)
  all_goals try first
    | exact id
    | assumption
    | apply chain <;> assumption
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case newSymbol fresh => exact added fresh _
  case register fresh _ => exact added fresh _
  case wellKnownNew h e fresh unbound => exact newName e fresh unbound
  case growBuffer allowed ih => cases allowed <;> exact ih

private theorem agree {entries : List RegistryEntry} {e a : RegistryEntry}
    (unique : (entries.map RegistryEntry.key).Nodup) (left : e ∈ entries)
    (right : a ∈ entries) (same : e.key = a.key) : e.symbol = a.symbol := by
  induction entries with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with rfl|he <;> rcases List.mem_cons.mp right with rfl|ha
    · rfl
    · exact (absent (List.mem_map.mpr ⟨_,ha,same.symm⟩)).elim
    · exact (absent (List.mem_map.mpr ⟨_,he,same⟩)).elim
    · exact ih rest he ha

/-- No equality assumption on the realms, their options or their
layouts is required. Both may have been initialized at different
execution points on the same agent. -/
theorem agreement (ok : Sound f) (first : Known r f) (second : Known t f)
    {x y : Row} (hx : x ∈ wellKnownSymbols r) (hy : y ∈ wellKnownSymbols t)
    (same : x.2.2 = y.2.2) : x.2.1 = y.2.1 :=
  agree ok.unique (first x hx).1 (second y hy).1 same


private def observed (f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.wellKnown e,out => e ∈ f.wellKnown ∧ out = .ok ()
  | _,_,_ => True

private theorem observe {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd f out) : observed f cmd out := by
  cases step <;> try exact True.intro
  case wellKnownNew => exact ⟨.head _,rfl⟩
  case wellKnownShared => exact ⟨by assumption,rfl⟩

private theorem seen {rows : List Row} (run : Runs δ h (reserve rows) f out) :
    ∀ x ∈ rows, record x ∈ f.wellKnown := by
  induction rows generalizing h with
  | nil => simp
  | cons e rows ih =>
    rw [reserve_cons] at run
    cases run with
    | step action rest =>
      obtain ⟨here,rfl⟩ := observe action
      intro x mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact rest.history.known.subset here
      · exact ih rest _ later

/-- Inversion of the actual initialization phase, including arbitrary
mixtures of first-time allocation and cross-realm sharing. -/
theorem opened (initial : Sound h) (run : Runs δ h (registerKeys r) f out) : Known r f := by
  intro e mem
  have present := seen (rows := wellKnownSymbols r) run e mem
  exact ⟨present,(preserved run initial).stored _ present⟩

private theorem row_ext {xs ys : List Row}
    (projection : xs.map (fun x => (x.1,x.2.2)) = ys.map (fun y => (y.1,y.2.2)))
    (ids : ∀ x ∈ xs, ∀ y ∈ ys, x.2.2 = y.2.2 → x.2.1 = y.2.1) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using projection.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at projection
      obtain ⟨⟨name,desc⟩,tail⟩ := projection
      have eq := ids x (.head _) y (.head _) desc
      rw [List.cons.injEq]
      exact And.intro (show x = y from Prod.ext name (Prod.ext eq desc))
        (ih tail (fun a ma b mb => ids a (.tail _ ma) b (.tail _ mb)))

/-- For any two successfully opened realms on one agent, all fifteen
canonical names designate the same symbol in each realm. -/
theorem shared {a b : Heap} {p : Program α} (initial : Sound h)
    (one : Runs δ h (registerKeys r) a (.ok ()))
    (later : Runs δ' a p b out) (two : Runs δ'' b (registerKeys t) f (.ok ())) :
    wellKnownSymbols r = wellKnownSymbols t := by
  have old := ((opened initial one).later later).later two
  have ok := preserved later (preserved one initial)
  exact row_ext rfl (fun _ hx _ hy => agreement (preserved two ok) old (opened ok two) hx hy)

end Ecma262.Runtime.SymbolAudit
