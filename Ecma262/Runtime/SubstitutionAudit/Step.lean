module

public import Ecma262.Runtime.SubstitutionAudit.References
public import Ecma262.Runtime.TemplateAudit.Untagged

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {s matched : JSString} {pos : Nat}
    {caps : Captures} {named : Option ObjectId} {a : Unit16} {tail : Units}

/-- A closed group consumes precisely the first greater-than delimiter
and the preceding name, even if the name is empty or ill-formed UTF-16. -/
theorem close (tail : Units) (found : 62 ∈ tail) :
    let n := tail.idxOf 62
    tail = tail.take n ++ (62 :: tail.drop (n+1)) ∧
      62 ∉ tail.take n ∧ n < tail.length := by
  intro n
  have lt : n < tail.length := List.idxOf_lt_length_iff.mpr found
  refine ⟨?_,?_,lt⟩
  · have eq := List.take_append_drop n tail
    rw [List.drop_eq_getElem_cons lt,List.getElem_idxOf lt] at eq
    exact eq.symm
  · unfold n
    clear lt n found
    induction tail with
    | nil => simp
    | cons a rest ih =>
      by_cases eq : a = 62
      · subst a; simp
      · simp [List.idxOf_cons,eq,Ne.symm eq,ih]

theorem named_key_fits (tail : Units) (size : (36 :: 60 :: tail).length < 2^53) :
    (tail.take (tail.idxOf 62)).length < 2^53 := by
  simp only [List.length_cons] at size
  rw [List.length_take]
  omega

/-- Value of a reference when there are no named captures. The second
component counts further units after the unit already read. -/
def literal (matched s : JSString) (pos : Nat) (caps : Captures) (a : Unit16) (rest : Units) :
    Units × Nat :=
  if a ≠ 36 then ([a],0) else
  match rest with
  | [] => ([36],0)
  | b :: tail =>
    match b.val with
    | 36 => ([36],1)
    | 96 => (s.val.take pos,1)
    | 38 => (matched.val,1)
    | 39 => (s.val.drop (min (pos + matched.val.length) s.val.length),1)
    | 60 => ([36,60],1)
    | _ => if Digit b then numbered b tail caps else ([36],0)

theorem literal_width (matched s : JSString) (pos : Nat) (caps : Captures) (a : Unit16)
    (rest : Units) : (literal matched s pos caps a rest).2 ≤ rest.length := by
  unfold literal
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  split
  · unfold numbered
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    dsimp only; split <;> simp
  · exact Nat.zero_le _

def namedValue (δ : Dispatch) (r : Realm) (obj : ObjectId) (name : Units) (count : Nat) :
    Effect (Units × Nat) :=
  followed (concatenate name) fun key =>
  followed (method δ obj (.get (.str key) (.object obj))) fun v =>
  if v = .undefined then success ([],count) else
    followed (coercion δ (toJSString r.options v)) fun t => success (t.val,count)

/-- Only a closed named reference with an actual groups object can
perform observable operations. The capture lookup is repeated on every
occurrence, with the heap left by the preceding coercion. -/
def reference (δ : Dispatch) (r : Realm) (matched s : JSString) (pos : Nat)
    (caps : Captures) (named : Option ObjectId) (a : Unit16) (rest : Units) : Effect (Units × Nat) :=
  let ordinary := success (literal matched s pos caps a rest)
  match named, rest with
  | some obj, b :: tail =>
    if a = 36 ∧ b.val = 60 ∧ 62 ∈ tail then
      namedValue δ r obj (tail.take (tail.idxOf 62)) (tail.idxOf 62 + 2)
    else ordinary
  | _,_ => ordinary

private theorem angle (obj : ObjectId) (tail : Units) :
    run δ (StringFn.substitutionStep r matched s pos caps (some obj) 36 (60::tail)) =
      reference δ r matched s pos caps (some obj) 36 (60::tail) := by
  by_cases present : 62 ∈ tail
  · have lt := List.idxOf_lt_length_iff.mpr present
    simp only [reference,show (60 : Unit16).val = 60 from rfl,present,true_and,ite_true,
      StringFn.substitutionStep,ne_eq,not_true_eq_false,ite_false,Nat.not_le.mpr lt,namedValue,
      Bind.bind,pure,Runtime.get,run_bind,run_if,run_done,joined,run_invoke,run_coercion]
  · have eq := List.idxOf_eq_length present
    simp only [reference,show (60 : Unit16).val = 60 from rfl,present,and_false,ite_false,
      literal,ne_eq,not_true_eq_false,StringFn.substitutionStep,eq,ge_iff_le,Nat.le_refl,ite_true]
    exact run_done _

theorem run_step (a : Unit16) (rest : Units) :
    run δ (StringFn.substitutionStep r matched s pos caps named a rest) =
      reference δ r matched s pos caps named a rest := by
  by_cases dollar : a = 36
  · subst a
    cases rest with
    | nil => cases named <;> exact run_done _
    | cons b tail =>
      by_cases lt : b.val = 60
      · have : b = 60 := Fin.ext lt
        subst b
        cases named with
        | none => exact run_done _
        | some obj => exact angle obj tail
      have reduced : reference δ r matched s pos caps named 36 (b::tail) =
          success (literal matched s pos caps 36 (b::tail)) := by
        cases named <;> simp [reference,lt]
      rw [reduced]
      simp only [StringFn.substitutionStep,literal,ne_eq,not_true_eq_false,ite_false]
      split <;> try contradiction
      all_goals try (rename_i eq; rw [eq]; exact run_done _)
      symm
      split <;> try contradiction
      symm
      unfold Digit
      rw [numeric]
      split <;> exact run_done _
  · have reduced : reference δ r matched s pos caps named a rest = success ([a],0) := by
      cases named <;> cases rest <;> simp [reference,literal,dollar]
    rw [reduced]
    simp only [StringFn.substitutionStep,dollar,ne_eq,not_false_eq_true,ite_true]
    exact run_done _

end Ecma262.Runtime.SubstitutionAudit
