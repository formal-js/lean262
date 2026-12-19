module

public import Ecma262.Runtime.StringIterator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringIterators
open UTF16

/-- Each iterator result is an ECMAScript String, even when it represents
a lone surrogate code point. No repair or scalar-value conversion occurs. -/
def chunk (p : CodePoint) : JSString :=
  ⟨encode p, by unfold encode; split <;> simp <;> decide⟩

def remaining (s : JSString) (i : Nat) :=
  (scan (s.val.drop i)).map (fun r => chunk r.point)

theorem traversal (s : JSString) :
    remaining s 0 = (stringToCodePoints s).map chunk ∧
    (remaining s 0).flatMap Subtype.val = s.val := by
  constructor
  · simp [remaining,stringToCodePoints,Function.comp_def]
  · rw [remaining,List.drop_zero,List.flatMap_map]
    exact scan_roundtrip _

private theorem head (u : Unit16) (tail : Units) :
    let r := readHead u tail
    scan (u :: tail) = r :: scan ((u :: tail).drop r.count) ∧
    (u :: tail).take r.count = encode r.point ∧ 0 < r.count ∧ r.count ≤ (u :: tail).length := by
  cases tail with
  | nil => simp [scan,readHead,readOne,encode_single]
  | cons v rest =>
    by_cases pair : lead u ∧ trail v
    · simp [scan,readHead,pair,encode_pair]
    · simp [scan,readHead,pair,readOne,encode_single]

theorem front (s : JSString) (i : Nat) (lt : i < s.val.length) :
    let r := codePointAt s ⟨i,lt⟩
    let j := i + r.count
    stringStep s i = some ((chunk r.point).val,j) ∧
      remaining s i = chunk r.point :: remaining s j ∧ i < j ∧ j ≤ s.val.length := by
  intro r j
  have info := head s.val[i] (s.val.drop (i+1))
  rw [← List.drop_eq_getElem_cons lt] at info
  change scan (s.val.drop i) = r :: scan ((s.val.drop i).drop r.count) ∧
    (s.val.drop i).take r.count = encode r.point ∧ 0 < r.count ∧ r.count ≤ (s.val.drop i).length at info
  obtain ⟨points,units,pos,bound⟩ := info
  rw [List.drop_drop] at points
  rw [List.length_drop] at bound
  refine ⟨?_,?_,Nat.lt_add_of_pos_right pos,by unfold j;omega⟩
  · simp only [stringStep,lt,dite_eq_left]
    rw [show (codePointAt s ⟨i,lt⟩).count = r.count from rfl,units]
    rfl
  · unfold remaining
    rw [points]
    rfl

theorem empty {s : JSString} {i : Nat} (h : remaining s i = []) : s.val.length ≤ i := by
  apply Classical.byContradiction; intro smaller
  rw [(front s i (Nat.lt_of_not_le smaller)).2.1] at h
  contradiction

theorem step {s : JSString} {i : Nat} {a : JSString} {rest : List JSString}
    (eq : remaining s i = a :: rest) :
    ∃ j, stringStep s i = some (a.val,j) ∧ remaining s j = rest ∧ i < j ∧ j ≤ s.val.length := by
  by_cases lt : i < s.val.length
  · obtain ⟨hit,all,more⟩ := front s i lt
    rw [all] at eq
    cases eq
    exact ⟨_,hit,rfl,more⟩
  · simp [remaining,List.drop_eq_nil_of_le (Nat.le_of_not_lt lt),scan] at eq

end Ecma262.Runtime.StringIterators
