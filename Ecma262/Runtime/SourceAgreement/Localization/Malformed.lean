module

public import Ecma262.Runtime.SourceAgreement.Localization.Point

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals
open Grammar.StringNumeric (Base)

private def bodyNodes (ds : List Nat) : List Node :=
  if ds = [] then []
  else [make (if 1114111 < numeralValue 16 ds then .NotCodePoint else .CodePoint)
    clear ds (pointNodes ds)]

def braceNodes (ds : List Nat) := literal [117] :: literal [123] :: bodyNodes ds

def limit (p : Nat) := if p = 120 then 2 else 4

/-- A failed template escape remembers exactly the digits it consumed.
For a braced escape, an out-of-range value is already invalid, even if a
closing brace follows. For a value in range the closing brace must be absent. -/
inductive Bad : List Nat → List Nat → List Node → Prop
  | zero (m : d ∈ Base.dec.codes) :
      Bad [48,d] rest [literal [48],unit .DecimalDigit d]
  | digit (lo : 49 ≤ p) (hi : p ≤ 57) :
      Bad [p] rest [unit .DecimalDigit p]
  | short (head : p = 120 ∨ p = 117)
      (split : Before Hex ds rest) (small : ds.length < limit p)
      (unbraced : p = 117 → (ds ++ rest).head? ≠ some 123) :
      Bad (p :: ds) rest (literal [p] :: ds.map (unit .HexDigit))
  | braced (split : Before Hex ds rest)
      (invalid : ds = [] ∨ 1114111 < numeralValue 16 ds ∨ rest.head? ≠ some 125) :
      Bad (117 :: 123 :: ds) rest (braceNodes ds)

private theorem short (p : Nat) (h : p = 120 ∨ p = 117)
    (valid : HexRun ds) (ne : ds ≠ []) (stop : nextIs HexDigit rest = false)
    (small : ds.length < limit p) : Bad (p :: ds) rest (literal [p] :: ds.map (unit .HexDigit)) := by
  refine .short h (beforeHex valid stop) small ?_
  intro _
  cases ds with
  | nil => contradiction
  | cons d ds => simp [(valid d (.head _)).notBrace.1]

theorem malformed (h : Hit c .NotEscapeSequence ds rest xs) : Bad ds rest xs := by
  obtain ⟨r,m,check,b⟩ := h.row
  change r ∈ rulesNotEscapeSequence at m
  simp only [rulesNotEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨d,mem,rfl,rfl⟩ := t.raw.last (digitTable .dec c)
    exact .zero mem
  · obtain ⟨d,mem,rfl,rfl⟩ := b.raw.last (digitTable .dec c)
    have ne : d ≠ 48 := by rintro rfl;contradiction
    have := decimal_mem mem
    exact Bad.digit (p := d) (by omega) (by omega)
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨rfl,rfl,stop⟩ := t.finalLook
    exact Bad.short (ds := []) (.inl rfl) (beforeHex (by simp [HexRun]) stop)
      (by unfold limit;decide) (by intro eq;cases eq)
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨d,mem,_,_,rfl,rfl,look⟩ := t.glyph (digitTable .hex c)
    obtain ⟨rfl,rfl,stop⟩ := look.finalLook
    exact short 120 (.inl rfl) (ds := [d]) (by simp [HexRun,Hex,mem]) (by simp) stop
      (by simp [limit])
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨stop,look⟩ := t.look
    obtain ⟨rfl,rfl,no⟩ := look.finalLook
    refine Bad.short (ds := []) (.inr rfl) (beforeHex (by simp [HexRun]) stop)
      (by unfold limit;decide) ?_
    intro _
    cases rest with
    | nil => simp
    | cons d tail => simpa [nextIs] using no
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨d,mem,_,_,rfl,rfl,look⟩ := t.glyph (digitTable .hex c)
    obtain ⟨rfl,rfl,stop⟩ := look.finalLook
    exact short 117 (.inr rfl) (ds := [d]) (by simp [HexRun,Hex,mem]) (by simp) stop
      (by simp [limit])
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨d,mem,_,_,rfl,rfl,u⟩ := t.glyph (digitTable .hex c)
    obtain ⟨e,ok,_,_,rfl,rfl,look⟩ := u.glyph (digitTable .hex c)
    obtain ⟨rfl,rfl,stop⟩ := look.finalLook
    exact short 117 (.inr rfl) (ds := [d,e]) (by simp [HexRun,Hex,mem,ok]) (by simp) stop
      (by simp [limit])
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨d,mem,_,_,rfl,rfl,u⟩ := t.glyph (digitTable .hex c)
    obtain ⟨e,ok,_,_,rfl,rfl,v⟩ := u.glyph (digitTable .hex c)
    obtain ⟨f,mf,_,_,rfl,rfl,look⟩ := v.glyph (digitTable .hex c)
    obtain ⟨rfl,rfl,stop⟩ := look.finalLook
    exact short 117 (.inr rfl) (ds := [d,e,f]) (by simp [HexRun,Hex,mem,ok,mf]) (by simp)
      stop (by simp [limit])
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,_,rfl,rfl,u⟩ := t.chars
    obtain ⟨rfl,rfl,stop⟩ := u.finalLook
    exact Bad.braced (ds := []) (beforeHex (by simp [HexRun]) stop) (.inl rfl)
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,_,rfl,rfl,u⟩ := t.chars
    obtain ⟨a,_,_,_,rfl,rfl,part,look⟩ := u.call
    obtain ⟨rfl,rfl,stop⟩ := look.finalLook
    obtain ⟨ne,valid,rfl,high⟩ := pointBad part
    simpa [braceNodes,bodyNodes,ne,high] using Bad.braced (beforeHex valid stop) (.inr (.inl high))
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,_,rfl,rfl,u⟩ := t.chars
    obtain ⟨a,_,_,_,rfl,rfl,part,look⟩ := u.call
    obtain ⟨stop,look'⟩ := look.look
    obtain ⟨rfl,rfl,no⟩ := look'.finalLook
    obtain ⟨ne,valid,rfl,ok⟩ := pointOK part
    have noBrace : rest.head? ≠ some 125 := by
      cases rest with
      | nil => simp
      | cons d tail => simpa [nextIs] using no
    have small := Nat.not_lt.mpr ok
    simpa [braceNodes,bodyNodes,ne,small] using
      Bad.braced (beforeHex valid stop) (.inr (.inr noBrace))


theorem Bad.lead (h : Bad ds rest xs) :
    ∃ d tail, ds = d :: tail ∧ ((48 ≤ d ∧ d ≤ 57) ∨ d = 120 ∨ d = 117) ∧
      (d = 48 → nextIs DecimalDigit (tail ++ rest) = true) := by
  cases h with
  | zero m => exact ⟨_,_,rfl,.inl ⟨by decide,by decide⟩,fun _ => hasDecimal m rest⟩
  | digit lo hi => exact ⟨_,_,rfl,.inl ⟨by omega,hi⟩,by intro;omega⟩
  | short head _ _ _ => exact ⟨_,_,rfl,.inr head,by intro;omega⟩
  | braced => exact ⟨_,_,rfl,.inr (.inr rfl),by intro;omega⟩

theorem Bad.notLine (h : Bad ds rest xs) : ∃ d tail, ds = d :: tail ∧ line d = false := by
  obtain ⟨d,tail,rfl,k,_⟩ := h.lead
  exact ⟨_,_,rfl,by simp [line];omega⟩

theorem badPredict (c : Config) : Predict c .NotEscapeSequence := by
  intro ds es r s xs ys x y eq
  have a := malformed x
  have b := malformed y
  cases a <;> cases b <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
  all_goals try omega
  case zero.zero =>
    obtain ⟨_,rfl,_⟩ := eq;exact ⟨rfl,rfl⟩
  case digit.digit =>
    obtain ⟨rfl,_⟩ := eq;exact ⟨rfl,rfl⟩
  case short.short _ _ _ _ l _ _ _ _ _ k _ =>
    obtain ⟨rfl,shared⟩ := eq
    cases (l.unique k shared).1
    exact ⟨rfl,rfl⟩
  case short.braced =>
    rename_i a b h split len open_ z _ _
    obtain ⟨rfl,shared⟩ := eq
    exact (open_ rfl (by rw [shared];rfl)).elim
  case braced.short =>
    rename_i a _ _ p b h split len open_
    obtain ⟨rfl,shared⟩ := eq
    exact (open_ rfl (by rw [←shared];rfl)).elim
  case braced.braced =>
    rename_i a h _ b k _
    cases (h.unique k eq.2.2).1
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
