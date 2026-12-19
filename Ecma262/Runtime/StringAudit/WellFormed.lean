module

public import Ecma262.Runtime.StringMethods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

/-- Trace of the code point loop used for IsStringWellFormedUnicode
and String.prototype.toWellFormed, starting at a UTF-16 code unit
offset. Its two results record validity and the repaired suffix. -/
inductive Traversal (s : JSString) : Nat → Bool → Units → Prop where
  | endOf : Traversal s s.val.length true []
  | step {i : Nat} (before : i < s.val.length)
      (tail : Traversal s (i + (codePointAt s ⟨i,before⟩).count) ok us) :
      Traversal s i (!(codePointAt s ⟨i,before⟩).unpaired && ok)
        (repair (codePointAt s ⟨i,before⟩) ++ us)

private theorem head (u : Unit16) (us : Units) :
    let rd := readHead u us
    scan (u::us) = rd :: scan ((u::us).drop rd.count) ∧
      0 < rd.count ∧ rd.count ≤ (u::us).length := by
  cases us with
  | nil => simp [readHead,readOne,scan]
  | cons v tail =>
    by_cases pair : lead u ∧ trail v
    · simp [scan,readHead,pair]
    · simp [scan,readHead,pair,readOne]

theorem trace (s : JSString) (i : Nat) (bound : i ≤ s.val.length) :
    Traversal s i ((scan (s.val.drop i)).all (!·.unpaired))
      ((scan (s.val.drop i)).flatMap repair) := by
  rcases Nat.eq_or_lt_of_le bound with rfl|lt
  · rw [List.drop_length]
    exact .endOf
  have rd := head s.val[i] (s.val.drop (i+1))
  rw [←List.drop_eq_getElem_cons lt] at rd
  let point := codePointAt s ⟨i,lt⟩
  change scan (s.val.drop i) = point :: scan ((s.val.drop i).drop point.count) ∧
    0 < point.count ∧ point.count ≤ (s.val.drop i).length at rd
  rw [List.drop_drop,List.length_drop] at rd
  rw [rd.1]
  exact .step lt (trace s (i+point.count) (by omega))
termination_by s.val.length - i
decreasing_by simp_wf; unfold point at rd; omega

theorem traversal (s : JSString) : Traversal s 0 (wellFormed s) (toWellFormed s).val := by
  simpa only [wellFormed,toWellFormed,List.drop_zero] using trace s 0 (Nat.zero_le _)

def repaired (r : Read) : Read := if r.unpaired then readOne 65533 else r

private theorem ordinary (u : Unit16) (xs : Units) (no : ¬lead u) :
    scan (u::xs) = readOne u :: scan xs := by
  cases xs with
  | nil => rfl
  | cons v tail => simp [scan,no]

private theorem one (u : Unit16) (xs : Units) :
    scan (repair (readOne u) ++ xs) = repaired (readOne u) :: scan xs := by
  by_cases bad : lead u ∨ trail u
  · simp only [repair,readOne,decide_eq_true bad,ite_true,List.cons_append,List.nil_append,
      repaired]
    exact ordinary _ _ (by decide)
  · simp only [repair,readOne,decide_eq_false bad,Bool.false_eq_true,ite_false,
      encode_single,List.cons_append,List.nil_append,repaired]
    simpa only [readOne,decide_eq_false bad] using ordinary u xs (fun h => bad (.inl h))

/-- Repair cannot create new surrogate pairs across a boundary.
Re-reading the output changes exactly the unpaired reads to U+FFFD. -/
theorem scan_repaired (us : Units) :
    scan ((scan us).flatMap repair) = (scan us).map repaired := by
  induction us using scan.induct with
  | case1 => rfl
  | case2 u => exact one u []
  | case3 u v tail valid ih =>
    rw [scan,dite_eq_left valid,List.flatMap_cons,List.map_cons]
    have pairUnits : repair ⟨pair u v valid,2,false⟩ = [u,v] := by simp only [repair,Bool.false_eq_true,ite_false,encode_pair]
    rw [pairUnits,List.cons_append,List.cons_append,List.nil_append,scan,dite_eq_left valid,ih]
    rfl
  | case4 u v tail no ih =>
    rw [scan,dite_eq_right no,List.flatMap_cons,List.map_cons,one,ih]

theorem repaired_well (s : JSString) : wellFormed (toWellFormed s) = true := by
  unfold wellFormed
  rw [toWellFormed,scan_repaired]
  apply List.all_eq_true.mpr
  intro r mem
  obtain ⟨orig,_,rfl⟩ := List.mem_map.mp mem
  unfold repaired
  split
  · rfl
  · simp_all

theorem unchanged (s : JSString) : toWellFormed s = s ↔ wellFormed s = true := by
  constructor
  · intro h
    exact h ▸ repaired_well s
  · intro ok
    apply Subtype.ext
    change (scan s.val).flatMap repair = s.val
    refine Eq.trans ?_ (scan_roundtrip s.val)
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r mem
    have no := List.all_eq_true.mp ok r mem
    simp only [Bool.not_eq_true'] at no
    simp [repair,no]

theorem idempotent (s : JSString) : toWellFormed (toWellFormed s) = toWellFormed s :=
  (unchanged _).mpr (repaired_well s)

theorem direct (r : Realm) (s : JSString) (args : List Value) :
    stringMethod r .isWellFormed (.string s) args = .done (.boolean (wellFormed s)) ∧
    stringMethod r .toWellFormed (.string s) args = .done (.string (toWellFormed s)) ∧
    (toWellFormed s).val.length = s.val.length ∧
    wellFormed (toWellFormed s) = true ∧ (toWellFormed s = s ↔ wellFormed s = true) :=
  ⟨rfl,rfl,repair_length _,repaired_well s,unchanged s⟩

end Ecma262.Runtime.StringAudit
