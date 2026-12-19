module

public import Ecma262.Grammar.TemplateAudit.Good

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

/-- Spellings are the code points after the backslash. The suffix is
kept so zero cannot accidentally consume the prefix of a decimal escape. -/
inductive Escape : List Nat → List Nat → CodePoint → Prop where
  | character {suffix : List Nat} {p : CodePoint} (specials : special n = false) (value : p.val = characterEscape n) :
      Escape [n] suffix p
  | zero {suffix : List Nat} (next : nextIs DecimalDigit suffix = false) : Escape [48] suffix 0
  | hex {suffix : List Nat} {p : CodePoint} (first : x ∈ Base.hex.codes) (second : y ∈ Base.hex.codes)
      (value : p.val = numeralValue 16 [x,y]) : Escape [120,x,y] suffix p
  | unicode {suffix digits code : List Nat} {p : CodePoint} (shape : (code = 117 :: digits ∧ digits.length = 4) ∨
        code = 117 :: 123 :: (digits ++ [125]))
      (nonempty : digits ≠ []) (valid : HexRun digits)
      (value : p.val = numeralValue 16 digits) : Escape code suffix p

private theorem digit {x : Nat} (m : x ∈ Base.hex.codes) :
    NumericText.digitValue x < 16 ∧
    NumericText.digitValue x = (if x ≤ 57 then x-48 else if x ≤ 70 then x-55 else x-87) := by
  have := digitBounds .hex m
  unfold NumericText.digitValue
  repeat' first | omega | split

private theorem two_digits {x y : Nat} (mx : x ∈ Base.hex.codes) (my : y ∈ Base.hex.codes) :
    ∃ p : CodePoint, p.val = numeralValue 16 [x,y] ∧
      NumericText.readDigits ⟨16,by decide⟩ [x,y] = some p.val := by
  obtain ⟨lt,eq⟩ := digit mx
  obtain ⟨lt',eq'⟩ := digit my
  let n := 16 * NumericText.digitValue x + NumericText.digitValue y
  have bound : n < 1114112 := by unfold n; omega
  refine ⟨⟨n,bound⟩,?_,?_⟩
  · simp [n,numeralValue,eq,eq']
  · simp [NumericText.readDigits,guard,lt,lt',n,Nat.mul_comm]

theorem asPoint_val (p : CodePoint) : asPoint p.val = some p := Grammar.asPoint_coe p

private theorem hex_value (hex : HexRun ds) (n : Nat) :
    ds.foldlM (m := Option) (fun acc x => do
      let d := NumericText.digitValue x
      guard (d < 16)
      return acc * 16 + d) n =
    some (ds.foldl (fun acc d => 16 * acc +
      (if d ≤ 57 then d-48 else if d ≤ 70 then d-55 else d-87)) n) := by
  induction ds generalizing n with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨small,eq⟩ := digit (hex x (.head _))
    rw [List.foldlM_cons,List.foldl_cons]
    rw [eq] at small
    simp only [guard,small,ite_true,eq,Nat.mul_comm n 16]
    exact ih (fun d h => hex d (.tail _ h)) _

private theorem unicode_digits (h : Hit c .UnicodeEscapeSequence ds rest xs)
    {p : CodePoint} (read : unicodeEscape ds = some p) :
    Escape ds rest p := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesUnicodeEscapeSequence at m
  rcases List.mem_cons.mp m with rfl|more
  · obtain ⟨a,_,rfl,_,t⟩ := d.chars
    obtain ⟨_,_,f⟩ := t.only
    obtain ⟨run,len⟩ := fourDigits f
    have ne : a ≠ [] := fun e => by simp [e] at len
    refine .unicode (.inl ⟨rfl,len⟩) ne run ?_
    obtain ⟨_,q,shape,decoded,mv⟩ := hit_unicode h
    cases Option.some.inj (read.symm.trans decoded)
    rcases shape with ⟨eq,_⟩|eq
    · have same := (List.cons.inj eq).2
      exact same ▸ mv
    · have first : 123 ∈ [].append a := (List.cons.inj eq).2.symm ▸ List.mem_cons_self
      exact ((run _ first).notBrace.1 rfl).elim
  · cases List.mem_singleton.mp more
    obtain ⟨_,_,rfl,_,t⟩ := d.chars
    obtain ⟨a,_,_,_,rfl,_,q,u⟩ := t.call
    obtain ⟨ne,run,_,bound⟩ := pointOK q
    obtain ⟨rfl,_⟩ := u.raw.bare
    refine .unicode (.inr rfl) ne run ?_
    have valid : NumericText.readDigits ⟨16,by decide⟩ a = some (numeralValue 16 a) := by
      have nonempty : a.isEmpty = false := by simpa using ne
      simp only [NumericText.readDigits,nonempty,Bool.not_false,guard,ite_true]
      exact hex_value run 0
    simp [unicodeEscape,valid,asPoint,show numeralValue 16 a < 1114112 by omega] at read
    exact (congrArg Fin.val read).symm

/-- Even in Annex B a valid template escape has one of the four
standard meanings. The hexadecimal values use the generated MV side
condition, so arbitrary leading zeros and surrogate code points work. -/
theorem escape (h : Hit c .TemplateEscapeSequence ds rest xs) :
    ∃ p, Escape ds rest p ∧ escapeSV (make .TemplateEscapeSequence clear ds xs) =
      some (UTF16.encode p) := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesTemplateEscapeSequence at m
  simp only [rulesTemplateEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · obtain ⟨sub,rfl,part⟩ := b.only
    obtain ⟨n,rfl,ok,_⟩ := character part
    have small := bound part (.head _)
    have limit : characterEscape n < 1114112 := by
      unfold characterEscape
      split <;> omega
    let p : CodePoint := ⟨characterEscape n,limit⟩
    refine ⟨p,.character ok rfl,?_⟩
    change (do
      let [n] := (make .CharacterEscapeSequence clear [n] sub).text | none
      return UTF16.encode (← asPoint (characterEscape n))) = _
    rw [text part]
    change Option.bind (asPoint p.val) _ = _
    rw [asPoint_val];rfl
  · obtain ⟨_,_,rfl,rfl,more⟩ := b.chars
    obtain ⟨rfl,rfl,look⟩ := more.finalLook
    exact ⟨0,.zero look,rfl⟩
  · obtain ⟨sub,rfl,part⟩ := b.only
    obtain ⟨x,mx,y,my,rfl,_⟩ := hexEscape part
    obtain ⟨p,mv,read⟩ := two_digits mx my
    refine ⟨p,.hex mx my mv,?_⟩
    change (do return UTF16.encode (← asPoint (← NumericText.readDigits ⟨16,by decide⟩
      (make .HexEscapeSequence clear [120,x,y] sub).text.tail))) = _
    rw [text part]
    simp [read,asPoint_val]
  · obtain ⟨sub,rfl,part⟩ := b.only
    obtain ⟨_,p,_,read,_⟩ := hit_unicode part
    refine ⟨p,unicode_digits part read,?_⟩
    change (do return UTF16.encode (← unicodeEscape
      (make .UnicodeEscapeSequence clear ds sub).text)) = _
    rw [text part,read];rfl

end Ecma262.Grammar.TemplateAudit
