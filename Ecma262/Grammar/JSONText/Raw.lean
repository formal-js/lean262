module

public import Ecma262.Grammar.JSONText.Syntax

@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser

theorem isHex_exact (n : Nat) : isHex n = true ↔ Hex n := by
  simp [isHex,Runtime.JSON.digit,Hex,or_assoc]

theorem Body.valid (h : Body xs ys) : stringTail xs = true := by
  induction h with
  | close => rfl
  | plain allowed _ ih =>
    rw [stringTail.eq_def]
    simp [allowed,ih]
  | escape allowed _ _ ih =>
    rw [stringTail.eq_def]
    simp only [show (92 : Unit16).val = 92 from rfl,allowed.facts.1,
      List.contains_iff_mem.mpr allowed,ih]
    rfl
  | unicode digits _ ih =>
    obtain ⟨a,b,c,d,_⟩ := digits
    rw [stringTail.eq_def]
    simp [show (92 : Unit16).val = 92 from rfl, show (117 : Unit16).val = 117 from rfl,
      isHex_exact,a,b,c,d,ih]

theorem stringTail_sound (valid : stringTail xs = true) : ∃ ys, Body xs ys := by
  induction xs using stringTail.induct with
  | case1 => contradiction
  | case2 u xs q =>
    have eq : u = (34 : Unit16) := Fin.ext (beq_iff_eq.mp q)
    rw [stringTail.eq_def] at valid
    simp [q] at valid
    subst u xs
    exact ⟨_,.close⟩
  | case3 u nq slash =>
    rw [stringTail.eq_def] at valid
    simp [nq,slash] at valid
  | case4 u nq slash v esc a b c d more ih =>
    rw [stringTail.eq_def] at valid
    simp only [nq,slash,esc,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,isHex_exact] at valid
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ok⟩ := valid
    obtain ⟨ys,tail⟩ := ih ok
    have e1 : u = (92 : Unit16) := Fin.ext (beq_iff_eq.mp slash)
    have e2 : v = (117 : Unit16) := Fin.ext (beq_iff_eq.mp esc)
    subst u v
    have small : quad a b c d < 65536 := by
      rw [← hex_equiv] at ha hb hc hd
      unfold quad
      omega
    exact ⟨⟨_,small⟩::ys,.unicode ⟨ha,hb,hc,hd,rfl⟩ tail⟩
  | case5 u nq slash v tail esc short =>
    rw [stringTail.eq_def] at valid
    simp [nq,slash,esc] at valid
  | case6 u nq slash v tail ne ih =>
    rw [stringTail.eq_def] at valid
    simp only [nq,slash,ne,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at valid
    have allowed : Short v := List.contains_iff_mem.mp valid.1
    have e1 : u = (92 : Unit16) := Fin.ext (beq_iff_eq.mp slash)
    subst u
    obtain ⟨ys,rest⟩ := ih valid.2
    exact ⟨⟨_,allowed.facts.2⟩::ys,.escape allowed rfl rest⟩
  | case7 u xs nq nb ih =>
    rw [stringTail.eq_def] at valid
    simp [nq,nb] at valid
    obtain ⟨ys,tail⟩ := ih valid.2
    exact ⟨_,.plain ⟨valid.1,by simpa using nq,by simpa using nb⟩ tail⟩

theorem stringTail_exact (xs : Units) : stringTail xs = true ↔ ∃ ys, Body xs ys :=
  ⟨stringTail_sound,fun ⟨_,h⟩ => h.valid⟩

/-- The two boundary tests in #sec-json.rawjson, steps 2–4. -/
def Endpoint (u : Unit16) : Prop :=
  (97 ≤ u.val ∧ u.val ≤ 122) ∨ (48 ≤ u.val ∧ u.val ≤ 57) ∨ u.val = 34

def Ends (us : Units) : Prop :=
  (∃ first rest, us = first :: rest ∧ (Endpoint first ∨ first.val = 45)) ∧
  ∃ last, us.getLast? = some last ∧ Endpoint last

def Primitive (us : Units) : Prop := Word us ∨ ∃ tail value, us = 34 :: tail ∧ Body tail value

theorem boundary_exact (u : Unit16) : boundary u = true ↔ Endpoint u := by
  simp [boundary,Runtime.JSON.digit,Endpoint,or_assoc]

theorem ends_exact (u : Unit16) (us : Units) :
    ((boundary u || u.val == 45) && (u::us).getLast?.any boundary) = true ↔ Ends (u::us) := by
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,boundary_exact,Ends]
  cases (u::us).getLast? <;> simp [boundary_exact]

theorem word_exact (us : Units) :
    (us == (lit "null").val || us == (lit "true").val || us == (lit "false").val ||
      numberToken (us.map Fin.val)) = true ↔ Word us := by
  simp only [Bool.or_eq_true,beq_iff_eq,number_exact]
  constructor
  · rintro (((rfl | rfl) | rfl) | num)
    · exact .null
    · exact .trueWord
    · exact .falseWord
    · exact .number num
  · intro h
    cases h with
    | null => exact .inl (.inl (.inl rfl))
    | trueWord => exact .inl (.inl (.inr rfl))
    | falseWord => exact .inl (.inr rfl)
    | number form => exact .inr form

theorem word_noquote (form : Word (u::us)) : u.val ≠ 34 := by
  cases form with
  | null | trueWord | falseWord => decide
  | number num =>
    have mem := num.clear u.val (by simp)
    simp at mem
    omega

theorem raw_primitive (us : Units) : rawToken us = true ↔ Ends us ∧ Primitive us := by
  cases us with
  | nil => simp [rawToken,Ends]
  | cons u us =>
    rw [rawToken,Bool.and_eq_true,ends_exact]
    by_cases quote : u.val = 34
    · have eq : u = (34 : Unit16) := Fin.ext quote
      subst u
      have no : ¬Word (34::us) := fun h => word_noquote h rfl
      simp [Primitive,no,show (34 : Unit16).val = 34 from rfl,stringTail_exact]
    · rw [ite_eq_right (by simpa using quote),word_exact]
      have ne : u ≠ (34 : Unit16) := fun eq => quote (congrArg Fin.val eq)
      simp [Primitive,ne]

theorem Primitive.document (form : Primitive us) : Document us := by
  rcases form with word | ⟨tail,value,rfl,body⟩
  · have lex : Lexical (us ++ []) [.atom] := .bare word trivial .nil
    exact ⟨_,by simpa using lex,.atom⟩
  · have lex : Lexical (34 :: tail ++ []) [.string] := .string body .nil
    exact ⟨_,by simpa using lex,.string⟩

theorem no_white_endpoint (space : White u) (endpt : Endpoint u) : False := by
  simp [White] at space
  unfold Endpoint at endpt
  omega

theorem no_trailing (empty : Lexical xs []) (ends : Ends (us ++ xs)) : xs = [] := by
  have spaces : ∀ u ∈ xs, White u := by
    clear ends
    generalize eq : ([] : List Kind) = ks at empty
    induction empty with
    | nil => simp
    | whitespace h _ ih =>
      intro u mem
      rcases List.mem_cons.mp mem with rfl | next
      · exact h
      · exact ih eq u next
    | _ => contradiction
  obtain ⟨last,found,allowed⟩ := ends.2
  rw [List.getLast?_append] at found
  cases eq : xs.getLast? with
  | none => exact List.getLast?_eq_none_iff.mp eq
  | some u =>
    rw [eq] at found
    change some u = some last at found
    cases found
    exact False.elim (no_white_endpoint (spaces _ (List.mem_of_getLast? eq)) allowed)

theorem first_ok (ends : Ends (u :: xs)) : Endpoint u ∨ u.val = 45 := by
  obtain ⟨first,rest,eq,ok⟩ := ends.1
  cases eq
  exact ok

theorem primitive_of_ends (doc : Document us) (ends : Ends us) : Primitive us := by
  obtain ⟨ks,lex,value⟩ := doc
  cases lex with
  | nil => cases value
  | whitespace space _ =>
    rcases first_ok ends with endpt | minus
    · exact False.elim (no_white_endpoint space endpt)
    · simp [White] at space; omega
  | punctuation mark _ =>
    have first := first_ok ends
    exfalso; cases mark <;> revert first <;> unfold Endpoint <;> decide
  | string body tail =>
    cases value
    have nil := no_trailing tail ends
    subst_vars
    exact .inr ⟨_,_,List.append_nil _,body⟩
  | bare word _ tail =>
    cases value
    have nil := no_trailing tail ends
    subst_vars
    rw [List.append_nil]
    exact .inl word

/-- On strings satisfying the two endpoint tests, JSON.rawJSON's
primitive recognizer is equivalent to the full ECMA-404 grammar. -/
theorem raw_exact (us : Units) : rawToken us = true ↔ Ends us ∧ Document us := by
  rw [raw_primitive]
  exact ⟨fun h => ⟨h.1,h.2.document⟩,fun h => ⟨h.1,primitive_of_ends h.2 h.1⟩⟩

end Ecma262.Grammar.JSONText
