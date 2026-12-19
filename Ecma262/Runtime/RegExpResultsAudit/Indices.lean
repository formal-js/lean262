module

public import Ecma262.Runtime.RegExpResultsAudit.Captures

@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ContainerIterators (pairHeap)
variable {xs rs : List Row} {ns : List Name} {x : Row} {cap : Capture}

def pair (r : Realm) (m : MatchRecord) : Recipe Value := fun h f v =>
  ∃ a, h.objects a = none ∧
    f = pairHeap r h a (.number (.ofInt m.start)) (.number (.ofInt m.stop)) ∧ v = .object a

def offset (r : Realm) : Capture → Recipe Value
  | none => immediate .undefined
  | some m => pair r m

def allocate (r : Realm) (s : JSString) : Capture → Program Value
  | none => .done .undefined
  | some m => do return .object (← getMatchIndexPair r s m)

theorem pair_iff (range : Range s cap) (arrays : Arrays δ) (h : Heap) (r : Realm) :
    Sim δ h (allocate r s cap) (offset r cap) (fun f _ => Keeps h f) := by
  cases cap with
  | none => exact Sim.done (Keeps.refl (h := h))
  | some m =>
    have ok : matchBounds s m = true := decide_eq_true (range m rfl)
    constructor
    · intro f out
      have eq : allocate r s (some m) = Program.bind
          (createArrayFromList r [.number (.ofInt m.start),.number (.ofInt m.stop)])
          (fun a => .done (.object a)) := by
        simp only [allocate,getMatchIndexPair,ok,↓reduceIte]; rfl
      rw [eq,Conventions.steps_iff]
      have law : ∀ f out, Runs δ h
          (createArrayFromList r [.number (.ofInt m.start),.number (.ofInt m.stop)]) f out ↔
          ArrayIteration.pair r (.number (.ofInt m.start)) (.number (.ofInt m.stop)) h f out := by
        intro f out
        change ReferenceRecords.run δ _ _ _ _ ↔ _
        rw [ArrayIteration.pair_iff arrays]
      constructor
      · rintro ⟨_,_,made,done⟩
        obtain ⟨a,free,rfl,rfl⟩ := (law _ _).mp made
        cases done
        exact ⟨_,⟨a,free,rfl,rfl⟩,rfl⟩
      · rintro ⟨_,⟨a,free,rfl,rfl⟩,rfl⟩
        exact ⟨_,_,(law _ _).mpr ⟨a,free,rfl,rfl⟩,.done⟩
    · rintro _ _ ⟨a,free,rfl,rfl⟩
      exact Keeps.update (Keeps.update (Keeps.refl.update free _) free _) free _
    · intro space
      obtain ⟨a,_,free⟩ := space.next 0
      exact ⟨_,_,⟨a,free,rfl,rfl⟩,((space.write _ _).write _ _).write _ _⟩

def offsets (r : Realm) (arr : ObjectId) (groups : Option ObjectId) :
    Nat → List Row → Recipe ObjectId
  | _,[] => immediate arr
  | i,x::xs => thenDo (offset r x.capture) fun val =>
      thenDo (emit arr groups i x.selected val) fun _ => offsets r arr groups (i+1) xs

def remainingPairs (r : Realm) (s : JSString) (arr : ObjectId) (groups : Option ObjectId)
    (ns : List Name) (i : Nat) (rs : List Row) : Program ObjectId := do
  for (record,j) in (rs.map Row.capture).zipIdx i do
    let value ← match record with
      | none => pure Value.undefined
      | some m => do pure (Value.object (← getMatchIndexPair r s m))
    putIndices arr groups ns j value
  return arr

theorem pairs_cons (pos : (none::ns)[i]? = some x.selected) :
    remainingPairs r s arr groups ns i (x::xs) =
      Program.bind (allocate r s x.capture) fun v =>
      Program.bind (give arr groups i x.selected v) fun _ =>
        remainingPairs r s arr groups ns (i+1) xs := by
  have same (v : Value) (p : Program (ForInStep PUnit)) :
      Program.bind (putIndices arr groups ns i v) (fun _ => p) =
      Program.bind (give arr groups i x.selected v) (fun _ => p) := by
    obtain ⟨_,_,sel⟩ := x
    dsimp only at pos ⊢
    cases i with
    | zero => cases pos; simp only [putIndices,give,Bind.bind,Program.bind_assoc]; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at pos
      cases sel <;> simp only [putIndices,give,Nat.zero_lt_succ,Nat.add_sub_cancel,pos,↓reduceIte,Bind.bind,Program.bind_assoc] <;> rfl
  obtain ⟨o,_,_⟩ := x
  cases o <;> simp only [remainingPairs,List.map_cons,List.zipIdx_cons,List.forIn_cons,
    allocate,same,Bind.bind,Program.bind_assoc] <;> rfl

theorem pair_loop (st : State root arr groups n h) (ordinary : OrdinaryMethods δ)
    (arrays : Arrays δ) (flag : groups.isSome = has)
    (legal : ∀ row ∈ rs, Within s has row) (align : (none::ns).drop i = rs.map Row.selected)
    (bound : i + rs.length ≤ n) :
    Sim δ h (remainingPairs r s arr groups ns i rs)
      (offsets r arr groups i rs) (fun f a => a = arr ∧ State root arr groups n f) := by
  induction rs generalizing i h with
  | nil => exact Sim.done ⟨rfl,st⟩
  | cons x xs ih =>
    have pos : (none::ns)[i]? = some x.selected := by
      rw [← List.head?_drop,align];rfl
    obtain ⟨⟨range,can⟩,rest⟩ := List.forall_mem_cons.mp legal
    rw [pairs_cons pos,offsets]
    refine (pair_iff range arrays h r).bind ?_
    intro m v kept
    simp only [List.length_cons] at bound
    refine ((st.later kept).emit ordinary arrays (by omega : i < n) v x.selected
      (fun t eq => flag.trans (can t eq))).chain ?_
    intro z _ state
    exact ih state rest (by rw [← List.drop_drop,align];rfl) (by omega)

def whole (j t : Nat) : Row := ⟨some ⟨j,t⟩,none,none⟩

def indices (r : Realm) (has : Bool) (j t : Nat) (rs : List Row) : Recipe ObjectId :=
  thenDo (fresh (ArrayInstances.initial r (rs.length+1))) fun a =>
  thenDo (attach a has) fun g => offsets r a g 0 (whole j t :: rs)

/-- Each participating capture allocates exactly one new pair. The name
and the numeric property both receive that very same object. Unmatched
captures allocate no pair. The length test is the domain of ArrayCreate,
including 2^32-1, where the draft's stricter assertion fails. -/
theorem indices_iff (r : Realm) (h : Heap) (ordinary : OrdinaryMethods δ)
    (arrays : Arrays δ) (legal : Legal s has [] rs)
    (bound : rs.length < 2^32 - 1) (range : j ≤ t ∧ t ≤ s.val.length) :
    Sim δ h (makeMatchIndicesIndexPairArray r s
      (some ⟨j,t⟩ :: rs.map Row.capture) (rs.map Row.selected) has)
      (indices r has j t rs) (fun f _ => Keeps h f) := by
  simp only [indices,makeMatchIndicesIndexPairArray,List.length_map,List.length_cons,
    Bind.bind]
  rw [ite_eq_left (show rs.length+1 ≤ 2^32-1 ∧ True from ⟨by omega,trivial⟩)]
  refine (start (by omega : rs.length+1 < 2^32) r δ h).bind ?_
  intro m arr st
  refine (st.attach arrays has).bind ?_
  rintro z g ⟨ok,flag⟩
  have valid : ∀ x ∈ whole j t :: rs, Within s has x := by
    refine List.forall_mem_cons.mpr ⟨⟨?_,by intros;contradiction⟩,legal.within⟩
    intro m eq
    cases eq
    exact range
  exact (pair_loop (r := r) (ns := rs.map Row.selected) (i := 0)
    ok ordinary arrays flag valid rfl (by simp)).weaken (fun _ _ post => post.2.frame)

end Ecma262.Runtime.RegExpResultsAudit
