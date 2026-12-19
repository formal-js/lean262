module

public import Ecma262.Grammar.JSONText.Structure
public import Ecma262.Grammar.JSONText.Strings
public import Ecma262.Grammar.JSONText.Numbers

@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser
open NumericText

def White (u : Unit16) : Prop := u.val ∈ [9,10,13,32]

inductive Structural : Unit16 → Parser.Token → Prop where
  | leftSquare : Structural 91 .leftSquare
  | rightSquare : Structural 93 .rightSquare
  | leftBrace : Structural 123 .leftBrace
  | rightBrace : Structural 125 .rightBrace
  | colon : Structural 58 .colon
  | comma : Structural 44 .comma

def Boundary (u : Unit16) : Prop := u.val = 34 ∨ White u ∨ ∃ tok, Structural u tok

def Delimited : Units → Prop
  | [] => True
  | u :: _ => Boundary u

inductive Bare (choice : Choice) : JSString → Value → Prop where
  | null : Bare choice (lit "null") .null
  | trueWord : Bare choice (lit "true") (.boolean true)
  | falseWord : Bare choice (lit "false") (.boolean false)
  | number (form : NumberSyntax (s.val.map Fin.val))
      (rounded : decimalNumber choice (s.val.map Fin.val) = some n) : Bare choice s (.number n)

/-- ECMA-404 §§3–4, 8–9. Whitespace separates tokens and contributes
no characters to a primitive's source. The end of a bare word has to be
a token boundary. In a document any following token is already separated
by whitespace or punctuation. -/
inductive Scan (choice : Choice) : Units → Tokens → Prop where
  | nil : Scan choice [] []
  | whitespace (allowed : White u) (next : Scan choice xs ts) : Scan choice (u::xs) ts
  | punctuation (mark : Structural u tok) (next : Scan choice xs ts) :
      Scan choice (u::xs) (tok::ts)
  | string (body : Body tail s.val) (spelling : source.val = 34 :: tail)
      (next : Scan choice xs ts) :
      Scan choice (34 :: tail ++ xs) (.literal source (.string s) :: ts)
  | bare (form : Bare choice source v) (sep : Delimited xs) (next : Scan choice xs ts) :
      Scan choice (source.val ++ xs) (.literal source v :: ts)

theorem punctuation_exact (u : Unit16) (t : Parser.Token) :
    punctuation u.val = some t ↔ Structural u t := by
  constructor
  · intro h
    unfold punctuation at h
    split at h <;> try contradiction
    all_goals
      rename_i eq
      cases h
      first
      | exact (show u = (91 : Unit16) from Fin.ext eq).symm ▸ Structural.leftSquare
      | exact (show u = (93 : Unit16) from Fin.ext eq).symm ▸ Structural.rightSquare
      | exact (show u = (123 : Unit16) from Fin.ext eq).symm ▸ Structural.leftBrace
      | exact (show u = (125 : Unit16) from Fin.ext eq).symm ▸ Structural.rightBrace
      | exact (show u = (58 : Unit16) from Fin.ext eq).symm ▸ Structural.colon
      | exact (show u = (44 : Unit16) from Fin.ext eq).symm ▸ Structural.comma
  · intro h
    cases h <;> rfl

theorem fromUnits_iff (us : Units) (s : JSString) : fromUnits us = some s ↔ s.val = us := by
  constructor
  · intro h; unfold fromUnits at h; split at h <;> cases h; rfl
  · rintro rfl
    simp [fromUnits,s.property]

theorem bare_sound (h : bareToken choice us = some tok) :
    ∃ s v, s.val = us ∧ tok = .literal s v ∧ Bare choice s v := by
  unfold bareToken at h
  obtain ⟨s,spell,run⟩ := Option.bind_eq_some_iff.mp h
  have val := (fromUnits_iff _ _).mp spell
  subst us
  split at run <;> rename_i a
  · rw [beq_iff_eq] at a; subst s; cases run; exact ⟨_,_,rfl,rfl,.null⟩
  split at run <;> rename_i b
  · rw [beq_iff_eq] at b; subst s; cases run; exact ⟨_,_,rfl,rfl,.trueWord⟩
  split at run <;> rename_i c
  · rw [beq_iff_eq] at c; subst s; cases run; exact ⟨_,_,rfl,rfl,.falseWord⟩
  simp [guard,Option.bind_eq_some_iff] at run
  obtain ⟨num,n,converted,rfl⟩ := run
  exact ⟨_,_,rfl,rfl,.number ((number_exact _).mp num) converted⟩

theorem number_not_word (s : JSString) (h : NumberSyntax (s.val.map Fin.val)) :
    s ≠ lit "null" ∧ s ≠ lit "true" ∧ s ≠ lit "false" := by
  have yes := (number_exact _).mpr h
  refine ⟨?_,?_,?_⟩ <;> intro same <;> subst s <;> contradiction

theorem Bare.token (form : Bare choice s v) :
    bareToken choice s.val = some (.literal s v) := by
  cases form with
  | null | trueWord | falseWord => rfl
  | number num result =>
    obtain ⟨a,b,c⟩ := number_not_word s num
    have a : s.val ≠ (lit "null").val := fun h => a (Subtype.ext h)
    have b : s.val ≠ (lit "true").val := fun h => b (Subtype.ext h)
    have c : s.val ≠ (lit "false").val := fun h => c (Subtype.ext h)
    simp [bareToken,(fromUnits_iff _ s).mpr rfl,a,b,c,(number_exact _).mpr num,guard,result]

theorem Bare.nonempty (form : Bare choice s v) : s.val ≠ [] := by
  cases form with
  | null | trueWord | falseWord => intro h; contradiction
  | number num _ =>
    have yes := (number_exact _).mpr num
    intro h
    rw [h] at yes
    contradiction

def Clear (xs : Digits) : Prop :=
  ∀ x ∈ xs, (48 ≤ x ∧ x ≤ 57) ∨ x ∈ [43,45,46,69,101]

theorem digits_clear (ds : DecimalMV.Valid xs) : Clear xs :=
  fun x mem => .inl (ds x mem)

theorem Clear.cons (h : Clear xs)
    (letter : (48 ≤ d ∧ d ≤ 57) ∨ d ∈ [43,45,46,69,101]) : Clear (d::xs) := by
  intro x mem; rcases List.mem_cons.mp mem with rfl | tail
  · exact letter
  · exact h x tail

theorem Clear.append (h : Clear xs) (k : Clear ys) : Clear (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (h x) (k x)

theorem SignedDigits.clear (s : SignedDigits xs) : Clear xs := by
  cases s with
  | plain ds _ => exact digits_clear ds
  | plus ds _ | minus ds _ => exact (digits_clear ds).cons (by simp)

theorem Exp.clear (s : Exp xs) : Clear xs := by
  cases s with
  | absent => simp [Clear]
  | present m num => exact num.clear.cons (by simp; omega)

theorem Suffix.clear (s : Suffix xs) : Clear xs := by
  cases s with
  | whole exp => exact exp.clear
  | point ds _ exp => exact ((digits_clear ds).cons (by simp)).append exp.clear

theorem Unsigned.clear (s : Unsigned xs) : Clear xs := by
  cases s with
  | zero tail => exact tail.clear.cons (by simp)
  | positive first ds tail => exact ((digits_clear ds).cons (.inl (by omega))).append tail.clear

theorem NumberSyntax.clear (s : NumberSyntax xs) : Clear xs := by
  cases s with
  | positive us => exact us.clear
  | negative us => exact us.clear.cons (by simp)

theorem Bare.clear (form : Bare choice s v) (u : Unit16) (mem : u ∈ s.val) :
    ¬Boundary u := by
  have ch : ((48 ≤ u.val ∧ u.val ≤ 57) ∨ u.val ∈ [43,45,46,69,101]) ∨
      97 ≤ u.val ∧ u.val ≤ 122 := by
    cases form with
    | null =>
      change u ∈ ([110,117,108,108] : Units) at mem
      simp at mem; rcases mem with rfl | rfl | rfl | rfl <;> decide
    | trueWord =>
      change u ∈ ([116,114,117,101] : Units) at mem
      simp at mem; rcases mem with rfl | rfl | rfl | rfl <;> decide
    | falseWord =>
      change u ∈ ([102,97,108,115,101] : Units) at mem
      simp at mem; rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    | number num _ => exact .inl (num.clear u.val (List.mem_map_of_mem mem))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ch
  rintro (quote | whitespace | ⟨tok,mark⟩)
  · omega
  · simp [White] at whitespace; omega
  · cases mark <;> revert ch <;> decide

end Ecma262.Grammar.JSONText
