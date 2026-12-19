module

public import Ecma262.Runtime.IteratorConsumeAudit.Includes

@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords IteratorVisitAudit
open ArgumentAudit (stepValue Collect)
open DestructuringAudit (cleanup)
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

/-- A prefix of successful IteratorStepValue calls with the same
iterator record. The heap, in contrast, is threaded afresh each time. -/
inductive Reads (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    Heap → List Value → Heap → Prop where
  | nil : Reads δ r it h [] h
  | cons (get : stepValue δ r it h mid (.ok (some v))) (rest : Reads δ r it mid vs f) :
      Reads δ r it h (v :: vs) f

def Misses (bound : Option Nat) (i : Nat) (search : Value) (vs : List Value) :=
  ∀ j (ok : j < vs.length), hit bound (i+j) search vs[j] = false

theorem misses_cons {bound : Option Nat} {i : Nat} {search x : Value} {xs : List Value} :
    Misses bound i search (x :: xs) ↔ hit bound i search x = false ∧ Misses bound (i+1) search xs := by
  constructor
  · intro all
    refine ⟨all 0 (by simp),?_⟩
    intro j valid
    rw [Nat.add_right_comm i 1 j]
    exact all (j+1) (by simpa)
  · rintro ⟨here,tail⟩ (_|j) valid
    · exact here
    · rw [List.getElem_cons_succ,show i + (j+1) = i + 1 + j by omega]
      exact tail j (by simpa using valid)

variable {δ : Dispatch} {r : Realm} {h mid f : Heap} {it : IteratorRecord}
    {search : Value} {bound : Option Nat} {i : Nat} {out : Outcome Value} {vs : List Value}

def terminal (δ : Dispatch) (r : Realm) (it : IteratorRecord) (search : Value)
    (bound : Option Nat) (i : Nat) : Effect Value := fun h f out =>
  (stepValue δ r it h f (.ok none) ∧ out = .ok (.boolean false)) ∨
  (∃ err, stepValue δ r it h f (.error err) ∧ out = .error err) ∨
  (∃ mid v, stepValue δ r it h mid (.ok (some v)) ∧ hit bound i search v = true ∧
    close δ it (.ok (.boolean true)) mid f out)

theorem exact_scan : Scan δ r it search bound i h f out ↔
    ∃ vs mid, Reads δ r it h vs mid ∧ Misses bound i search vs ∧
      terminal δ r it search bound (i+vs.length) mid f out := by
  constructor
  · intro run
    induction run with
    | done last => exact ⟨[],_,.nil,by simp [Misses],.inl ⟨last,rfl⟩⟩
    | fail last => exact ⟨[],_,.nil,by simp [Misses],.inr (.inl ⟨_,last,rfl⟩)⟩
    | found get yes finish => exact ⟨[],_,.nil,by simp [Misses],.inr (.inr ⟨_,_,get,yes,finish⟩)⟩
    | more get no _ ih =>
      obtain ⟨xs,_,steps,miss,endStep⟩ := ih
      refine ⟨_::xs,_,.cons get steps,misses_cons.mpr ⟨no,miss⟩,?_⟩
      rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm]
      exact endStep
  · rintro ⟨_,_,read,miss,endStep⟩
    induction read generalizing i with
    | nil =>
      rcases endStep with ⟨last,rfl⟩|⟨_,last,rfl⟩|⟨_,_,get,yes,finish⟩
      · exact .done last
      · exact .fail last
      · exact .found get yes finish
    | cons get _ ih =>
      rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm] at endStep
      obtain ⟨no,rest⟩ := misses_cons.mp miss
      exact .more get no (ih rest endStep)

theorem eligible {n : Nat} {v : Value} :
    hit (some n) i search v = true ↔ n ≤ i ∧ v.sameValueZero search = true := by
  simp [hit,waiting]

theorem first_hit {n : Nat} :
    Scan δ r it search (some n) 0 h f (.ok (.boolean true)) ↔
      ∃ vs pre mid v, Reads δ r it h vs pre ∧
        (∀ j (ok : j < vs.length), n ≤ j → vs[j].sameValueZero search = false) ∧
        stepValue δ r it pre mid (.ok (some v)) ∧ n ≤ vs.length ∧ v.sameValueZero search = true ∧
        (cleanup δ it mid f (.ok none) ∨ ∃ o, cleanup δ it mid f (.ok (some (.object o)))) := by
  rw [exact_scan]
  simp only [Misses,terminal,Nat.zero_add,eligible,normal_ok]
  constructor
  · rintro ⟨vs,_,get,no,(⟨_,bad⟩|⟨_,_,bad⟩|⟨_,v,last,⟨nle,eq⟩,_,finish⟩)⟩
    · cases bad
    · cases bad
    exact ⟨vs,_,_,v,get,fun j ok past => Bool.eq_false_iff.mpr (fun yes =>
      Bool.false_ne_true ((no j ok).symm.trans (eligible.mpr ⟨past,yes⟩))),last,nle,eq,finish⟩
  · rintro ⟨vs,_,_,v,get,no,last,nle,eq,finish⟩
    refine ⟨vs,_,get,?_,.inr (.inr ⟨_,v,last,⟨nle,eq⟩,True.intro,finish⟩)⟩
    intro j ok
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨past,hit⟩ := eligible.mp yes
    exact Bool.false_ne_true ((no j ok past).symm.trans hit)

theorem unbounded : Scan δ r it search none i h f out ↔
    ∃ vs mid, Reads δ r it h vs mid ∧
      ((stepValue δ r it mid f (.ok none) ∧ out = .ok (.boolean false)) ∨
       ∃ err, stepValue δ r it mid f (.error err) ∧ out = .error err) := by
  rw [exact_scan]
  simp [Misses,terminal,hit,waiting]

theorem exhausted : Scan δ r it search bound 0 h f (.ok (.boolean false)) ↔
    ∃ vs m, Reads δ r it h vs m ∧ Misses bound 0 search vs ∧ stepValue δ r it m f (.ok none) := by
  rw [exact_scan]
  simp [terminal,normal_ok]

/-- A scan throws either during its first failed step or as a consequence
of closing on its first hit. A primitive return value is observable here
as a TypeError even when the searched-for value has been found. -/
theorem abrupt {e : Abrupt} : Scan δ r it search bound 0 h f (.error e) ↔
    ∃ vs m, Reads δ r it h vs m ∧ Misses bound 0 search vs ∧
      (stepValue δ r it m f (.error e) ∨
       ∃ z v, stepValue δ r it m z (.ok (some v)) ∧ hit bound vs.length search v = true ∧
         (cleanup δ it z f (.error e) ∨
          ∃ reply, cleanup δ it z f (.ok (some reply)) ∧ reply.kind ≠ .object ∧ e = .fault .typeError)) := by
  rw [exact_scan]
  simp [terminal,normal_error]

end Ecma262.Runtime.IteratorConsumeAudit
