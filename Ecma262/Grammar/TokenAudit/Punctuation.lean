module

public import Ecma262.Grammar.TokenAudit.Question

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! §12.8 Punctuators. Exact recognizers, then the actual longest-input-
element decision for the optional chaining / conditional ambiguity. -/

namespace Ecma262.Grammar.TokenAudit

open Notation

variable {c : Config} {g : Goal} {src chunk tail rest : Source} {nt : NT}

def other := literals
  ["{","(",")","[","]",".","...",";",",","<",">","<=",">=","==","!=","===","!==",
   "+","-","*","%","**","++","--","<<",">>",">>>","&","|","^","!","~","&&","||",
   "??","?",":","=","+=","-=","*=","%=","**=","<<=",">>=",">>>=","&=","|=","^=",
   "&&=","||=","??=","=>"]

theorem fixed {table : List (List Nat)} (eq : productions c nt = rows .chars table) :
    lexical c nt src rest ↔ ∃ part : Source, src = part ++ rest ∧ part.map Fin.val ∈ table := by
  unfold lexical
  rw [rows_iff eq]
  simp only [chars_input]
  constructor
  · rintro ⟨_,h,x,e,rfl⟩
    exact ⟨x,e,h⟩
  · rintro ⟨x,e,h⟩
    exact ⟨_,h,x,e,rfl⟩

theorem div_iff : lexical c .DivPunctuator src rest ↔
    ∃ part : Source, src = part ++ rest ∧ part.map Fin.val ∈ [[47],[47,61]] := fixed rfl

theorem brace_iff : lexical c .RightBracePunctuator src rest ↔
    src = 125 :: rest := by
  rw [fixed (table := [[125]]) rfl]
  constructor
  · rintro ⟨part,e,h⟩
    obtain rfl : part = [125] := (List.map_inj_right (fun _ _ h => Fin.ext h)).mp
      (List.mem_singleton.mp h)
    exact e
  · rintro rfl
    exact ⟨[125],rfl,by decide⟩

theorem optional_iff : lexical c .OptionalChainingPunctuator src rest ↔
    src = 63 :: 46 :: rest ∧ ¬namedPrefix c .DecimalDigit rest := by
  constructor
  · intro h
    obtain ⟨r,_,mem,_,_,d,_⟩ := alternative_iff.mp h
    obtain rfl := List.mem_singleton.mp (show r ∈ rulesOptionalChainingPunctuator from mem)
    obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp d
    obtain rfl := empty_iff.mp ((lookahead_iff _ _).mp b).2
    obtain ⟨part,e,val⟩ := chars_input.mp a
    have e' : part = [63,46] := (List.map_inj_right (fun _ _ h => Fin.ext h)).mp val
    subst part src
    exact ⟨rfl,(optional_chaining c rest).mp h⟩
  · rintro ⟨rfl,no⟩
    exact (optional_chaining c rest).mpr no

theorem punctuator_iff : lexical c .Punctuator src rest ↔
    (src = 63 :: 46 :: rest ∧ ¬namedPrefix c .DecimalDigit rest) ∨
    ∃ part : Source, src = part ++ rest ∧ part.map Fin.val ∈ other := by
  rw [branches (ns := [.OptionalChainingPunctuator,.OtherPunctuator]) rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  exact or_congr optional_iff (fixed (one_of_rules c .punctuator))


private theorem other_after_dot :
    (∃ part : Source, 63 :: 46 :: tail = part ++ rest ∧ part.map Fin.val ∈ other) ↔
    rest = 46 :: tail := by
  constructor
  · rintro ⟨part,eq,mem⟩
    have checked : other.all (fun w => w != [] &&
        (w.head? != some 63 || w[1]? != some 46)) = true := by decide
    have ok := List.all_eq_true.mp checked _ mem
    cases part with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      cases xs with
      | nil => exact eq'.symm
      | cons y ys =>
        obtain ⟨rfl,_⟩ := List.cons.inj eq'
        contradiction
  · rintro rfl
    exact ⟨[63],rfl,by decide⟩

theorem question_dot_iff : lexical c g.nt (63 :: 46 :: tail) rest ↔
    (rest = tail ∧ ¬namedPrefix c .DecimalDigit tail) ∨ rest = 46 :: tail := by
  rw [Question.only,punctuator_iff,other_after_dot]
  simp only [List.cons.injEq,true_and]
  exact or_congr (by constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩) Iff.rfl


def decimal : Source → Bool
  | [] => false
  | p :: _ => 48 ≤ p.val && p.val ≤ 57

theorem decimal_iff : namedPrefix c .DecimalDigit tail ↔ decimal tail = true := by
  rw [← (named_lookaheads c _).1]
  cases tail with
  | nil => exact Iff.rfl
  | cons p ps =>
    change (DecimalDigit.contains [p.val] && true) = true ↔ _
    simp [DecimalDigit,decimal]
    omega

/-- The longest match for every possible suffix, with arbitrary flags and
lexical goal. A digit after the dot leaves that dot on the input. -/
theorem longest_iff : Longest c g (63 :: 46 :: tail) chunk rest ↔
    if decimal tail then chunk = [63] ∧ rest = 46 :: tail
    else chunk = [63,46] ∧ rest = tail := by
  have result : ∀ (x y : Source), 63 :: 46 :: tail = x ++ y → x ≠ [] →
      ((y = tail ∧ ¬decimal tail = true) ∨ y = 46 :: tail) →
      (y = tail ∨ decimal tail = true) → Longest c g (63 :: 46 :: tail) x y := by
    intro x y e ne recg big
    refine ⟨e,ne,question_dot_iff.mpr ?_,?_,fun h => (Question.no (by decide) h).elim⟩
    · rwa [decimal_iff]
    · intro other match'
      rw [question_dot_iff,decimal_iff] at match'
      rcases recg with ⟨rfl,_⟩|rfl <;> rcases match' with ⟨rfl,_⟩|rfl <;>
        simp_all
  split
  · rename_i digit
    have yes := result [63] (46 :: tail) rfl (by decide) (.inr rfl) (.inr digit)
    exact ⟨fun h => h.unique yes,by rintro ⟨rfl,rfl⟩; exact yes⟩
  · rename_i no
    have yes := result [63,46] tail rfl (by decide) (.inl ⟨rfl,no⟩) (.inl rfl)
    exact ⟨fun h => h.unique yes,by rintro ⟨rfl,rfl⟩; exact yes⟩

theorem scan_question {first pending regexp template gs tokens} :
    Scan c first pending ((regexp,template)::gs) (63 :: 46 :: tail) tokens ↔
    ∃ more, tokens = ⟨if decimal tail then [63] else [63,46],containsLT pending,pending⟩ :: more ∧
      Scan c false [] gs (if decimal tail then 46 :: tail else tail) more := by
  constructor
  · intro h
    cases h with
    | discard _ skip => exact (Question.keep skip).elim
    | emit step _ next =>
      have e := longest_iff.mp step
      split at e <;> rename_i hd <;> obtain ⟨rfl,rfl⟩ := e <;> simp [hd] <;>
        exact next
  · rintro ⟨more,rfl,next⟩
    exact .emit (longest_iff.mpr (by split <;> simp)) Question.keep next

end Ecma262.Grammar.TokenAudit
