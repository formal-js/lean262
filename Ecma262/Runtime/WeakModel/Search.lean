module

public import Ecma262.Runtime.WeakModel.Liveness

@[expose] public section

namespace Ecma262.Runtime.WeakModel.Query
open WeakProcessing

variable {s : Site} {w : World} {h : Heap} {xs ys : Targets} {q : Query} {v : Value}

/-- Every target on which the control or result of this computation
can depend. Both outcomes of every nonempty WeakRef are explored.
This overenumerates when a referent is encountered twice. -/
def support (h : Heap) : Query → Targets
  | .deref recv next =>
    match recv with
    | .object o =>
      match h.objects o with
      | some c =>
        match c.weakRefTarget with
        | some (some u) =>
          u :: (support h (next .undefined) ++
            support {h with keptAlive := h.keptAlive ++ [u]} (next u))
        | some none => support h (next .undefined)
        | none => []
      | none => []
    | _ => []
  | _ => []

theorem support_ext (same : ∀ u ∈ q.support h, u ∈ xs ↔ u ∈ ys) :
    q.evaluate xs h = q.evaluate ys h := by
  induction q generalizing h with
  | quiet | equal | get => rfl
  | deref recv next ih =>
    simp only [evaluate]
    cases recv <;> try rfl
    rename_i o
    cases found : h.objects o with
    | none => simp [dereference,found]
    | some c =>
      cases target : c.weakRefTarget with
      | none => simp [dereference,found,target,refResult,invalid]
      | some slot =>
        cases slot with
        | none =>
          simp only [support,found,target] at same
          simpa [dereference,found,target,refResult] using ih .undefined same
        | some u =>
          simp only [support,found,target] at same
          have eq := same u (.head _)
          by_cases mem : u ∈ ys
          · simp only [dereference,found,Option.map_some,target,refResult,eq.mpr mem,mem,
              ↓reduceIte]
            exact ih _ (fun z hz => same z (.tail _ (List.mem_append_left _ hz)))
          · have notIn : u ∉ xs := mt eq.mp mem
            simp only [dereference,found,Option.map_some,target,refResult,notIn,mem,
              ↓reduceIte]
            exact ih _ (fun z hz => same z (.tail _ (List.mem_append_right _ hz)))

def relevant (s : Site) (w : World) (q : Query) (v : Value) : Targets :=
  v :: (q.support (w s.agent)).map (s.names.name s.agent)

theorem shrink (member : v ∈ xs) (allowed : identities xs)
    (dead : ¬Live (s.code (some q)) w xs) :
    ∃ ys : Targets, ys.Sublist (relevant s w q v) ∧ v ∈ ys ∧ identities ys ∧
      ¬Live (s.code (some q)) w ys := by
  let ys := (relevant s w q v).filter (fun u => xs.contains u)
  have membership (u : Value) : u ∈ ys ↔ u ∈ relevant s w q v ∧ u ∈ xs := by
    simp [ys]
  have subset (u) (inYs : u ∈ ys) : u ∈ xs := ((membership u).mp inYs).2
  have eq : q.evaluate (s.names.targets s.agent ys) (w s.agent) =
      q.evaluate (s.names.targets s.agent xs) (w s.agent) := by
    apply support_ext
    intro u hu
    rw [Names.mem_targets,Names.mem_targets,membership]
    exact and_iff_right (.tail _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
  refine ⟨ys,List.filter_sublist,(membership v).mpr ⟨.head _,member⟩,
    fun z hz => allowed z (subset z hz),?_⟩
  rw [live_iff] at dead ⊢
  apply mt _ dead
  refine Or.imp ?_ ?_
  · rintro ⟨a,z,mem,kept⟩
    exact ⟨a,z,subset _ mem,kept⟩
  · simp only [seenAny,eq,Option.any_eq_true,List.any_eq_true,List.contains_iff_mem]
    rintro ⟨out,eval,u,seen,mem⟩
    exact ⟨out,eval,u,seen,subset _ mem⟩

/-- Even though arbitrary object and symbol identities may be placed
in a mask, checking every sublist of this one finite list suffices. -/
theorem finite_iff :
    IndividuallyLive (s.code (some q)) w v ↔
    ∀ xs : Targets, xs.Sublist (relevant s w q v) → identities xs → v ∈ xs →
      Live (s.code (some q)) w xs := by
  refine ⟨fun live xs _ => live xs,?_⟩
  intro test xs allowed member
  apply Classical.byContradiction
  intro dead
  obtain ⟨ys,sub,mem,ids,empty⟩ := shrink member allowed dead
  exact empty (test ys sub ids mem)

def masks : Targets → List Targets
  | [] => [[]]
  | u :: us => let more := masks us; more ++ more.map (u :: ·)

theorem mask_mem : xs ∈ masks ys ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp [masks]
  | cons u ys ih =>
    simp only [masks,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (h|⟨ys,h,rfl⟩)
      · exact h.cons _
      · exact h.cons_cons _
    · intro h
      cases h with
      | cons _ h => exact .inl h
      | cons_cons _ h => exact .inr ⟨_,h,rfl⟩

/-- A finite census of the agents with nonempty kept lists. Agents
without any such roots need not be enumerated. -/
def Covers (w : World) (agents : List Nat) : Prop :=
  ∀ a u, u ∈ (w a).keptAlive → a ∈ agents

def kept (s : Site) (w : World) (agents : List Nat) (xs : Targets) : Bool :=
  agents.any fun a => (w a).keptAlive.any fun u => xs.contains (s.names.name a u)

def individual (s : Site) (w : World) (q : Query) (agents : List Nat) (v : Value) : Bool :=
  (masks (relevant s w q v)).all fun xs =>
    if xs.contains v && xs.all (fun u => decide (u.kind = .object ∨ u.kind = .symbol))
    then kept s w agents xs || seenAny s w q xs
    else true

theorem individual_iff {agents : List Nat} (allAgents : Covers w agents) :
    individual s w q agents v = true ↔ IndividuallyLive (s.code (some q)) w v := by
  have exactList (xs : Targets) : kept s w agents xs = true ↔
      ∃ a u, s.names.name a u ∈ xs ∧ u ∈ (w a).keptAlive := by
    simp only [kept,List.any_eq_true,List.contains_iff_mem]
    exact ⟨fun ⟨a,_,u,held,mem⟩ => ⟨a,u,mem,held⟩,
      fun ⟨a,u,mem,held⟩ => ⟨a,allAgents a u held,u,held,mem⟩⟩
  rw [individual,List.all_eq_true,finite_iff]
  apply forall_congr'
  intro xs
  rw [mask_mem]
  apply forall_congr'
  intro _
  simp only [live_iff,←exactList,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true,decide_eq_true_eq,identities]
  split
  · rename_i ok
    rw [Bool.or_eq_true]
    exact ⟨fun yes _ _ => yes,fun test => test ok.2 ok.1⟩
  · rename_i no
    exact ⟨fun _ ids mem => False.elim (no ⟨mem,ids⟩),fun _ => rfl⟩

/-- A negative result witnesses an actual permitted dead set. It is
not a requirement that an implementation collect any such set. -/
theorem collectible_iff {agents : List Nat} (coverage : Covers w agents) :
    individual s w q agents v = false ↔
      ∃ sweep : Sweep (s.code (some q)) w, v ∈ sweep.targets := by
  rw [←Bool.not_eq_true,individual_iff coverage,individually_iff]
  exact ⟨fun h => Classical.byContradiction (fun no =>
    h (fun sweep hit => no ⟨sweep,hit⟩)),fun ⟨sweep,hit⟩ h => h sweep hit⟩

end Ecma262.Runtime.WeakModel.Query
