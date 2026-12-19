module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Spelling

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastPunctuation
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- This table depends only on the grammar. Searching a bucket examines
only the literal spellings with the same first code point. -/
def buckets : Array (List (List Nat)) :=
  ((List.range 128).map fun n => table.filter (fun w => w.head? == some n)).toArray

def bucket (p : CodePoint) : List (List Nat) := buckets[p.val]?.getD []

theorem bucket_iff {p : CodePoint} {w : List Nat} :
    w ∈ bucket p ↔ w ∈ table ∧ w.head? = some p.val := by
  have inRange : table.all (fun x => (x.head?.getD 128) < 128) = true := by decide
  simp only [bucket,buckets,List.getElem?_toArray,List.getElem?_map]
  by_cases bad : p.val < 128
  · simp [List.getElem?_range bad]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    simp only [Option.map_none,Option.getD_none,List.not_mem_nil,false_iff]
    rintro ⟨mem,hw⟩
    have bound := List.all_eq_true.mp inRange _ mem
    rw [hw] at bound
    exact bad (of_decide_eq_true bound)

/-- Only the first four code points can be inspected. This bound is
checked against the grammar and is not a cutoff on generated parses. -/
theorem width {p : CodePoint} {w : List Nat} (h : w ∈ bucket p) : w.length ≤ 4 :=
  of_decide_eq_true (List.all_eq_true.mp (show table.all (fun t => t.length ≤ 4) = true
    by decide) _ (bucket_iff.mp h).1)

def best (src : Source) : List (List Nat) → Nat
  | [] => 0
  | w :: ws =>
    let m := best src ws
    if initial w src then max w.length m else m

variable {src : Source} {ws : List (List Nat)} {w : List Nat}

theorem covered (mem : w ∈ ws) (pre : initial w src) : w.length ≤ best src ws := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · simp only [best,pre,ite_true]; omega
    · have le := ih m
      simp only [best]
      split <;> omega

theorem hit (pos : 0 < best src ws) :
    (src.take (best src ws)).map Fin.val ∈ ws ∧ best src ws ≤ src.length := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    simp only [best] at pos ⊢
    split <;> rename_i pre
    · by_cases short : best src xs ≤ x.length
      · rw [Nat.max_eq_left short]
        refine ⟨List.mem_cons.mpr (.inl (initial_iff.mp pre)),?_⟩
        obtain ⟨part,rest,rfl,rfl⟩ := begins.mp pre
        simp
      · rw [Nat.max_eq_right (by omega)]
        obtain ⟨m,b⟩ := ih (by omega)
        exact ⟨List.mem_cons.mpr (.inr m),b⟩
    · simp only [pre,Bool.false_eq_true,ite_false] at pos
      obtain ⟨m,b⟩ := ih pos
      exact ⟨List.mem_cons.mpr (.inr m),b⟩

variable {c : Config} {g : Goal} {p : CodePoint} {tail : Source}

theorem first (pos : 0 < best src (bucket p)) : p.val ∈ heads := by
  obtain ⟨m,e⟩ := bucket_iff.mp (hit pos).1
  have checked : table.all (fun w => heads.contains (w.head?.getD 0)) = true := by decide
  have mem := List.all_eq_true.mp checked _ m
  rw [e] at mem
  exact List.contains_iff_mem.mp mem

theorem longest (guard : Safe g p tail) (plain : ¬ (p = 63 ∧ tail.head? = some 46))
    (pos : 0 < best (p :: tail) (bucket p)) :
    Longest c g (p :: tail) ((p :: tail).take (best (p :: tail) (bucket p)))
      ((p :: tail).drop (best (p :: tail) (bucket p))) := by
  obtain ⟨m,b⟩ := hit pos
  refine ⟨(List.take_append_drop _ _).symm,?_,(spelling guard plain).mpr
    ⟨_,(List.take_append_drop _ _).symm,(bucket_iff.mp m).1⟩,?_,?_⟩
  · intro nil
    have eq := congrArg List.length nil
    rw [List.length_take,List.length_nil] at eq
    omega
  · intro rest recg
    obtain ⟨part,e,mem⟩ := (spelling guard plain).mp recg
    have head : (part.map Fin.val).head? = some p.val := by
      cases part with
      | nil => exact absurd mem (show ([] : List Nat) ∉ table by decide)
      | cons q qs => rw [(List.cons.inj e).1]; rfl
    have length := covered (bucket_iff.mpr ⟨mem,head⟩) (begins.mpr ⟨part,rest,e,rfl⟩)
    have len := congrArg List.length e
    rw [List.length_map] at length
    rw [List.length_append] at len
    rw [List.length_drop]
    omega
  · intro h
    exact (no guard (by cases g <;> decide) h).elim

end Ecma262.Grammar.TokenAudit.FastPunctuation
