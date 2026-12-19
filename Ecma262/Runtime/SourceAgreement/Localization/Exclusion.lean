module

public import Ecma262.Runtime.SourceAgreement.Localization.Malformed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals

private inductive Good : List Nat → List Nat → Prop
  | character (n : d < 48 ∨ 57 < d) (x : d ≠ 120) (u : d ≠ 117) : Good [d] s
  | zero (look : nextIs DecimalDigit s = false) : Good [48] s
  | fixed (letter : p = 120 ∨ p = 117) (hex : HexRun ds) (count : ds.length = limit p) :
      Good (p :: ds) s
  | braced (ne : ds ≠ []) (hex : HexRun ds) (ok : numeralValue 16 ds ≤ 1114111) :
      Good (117 :: 123 :: (ds ++ [125])) s

private theorem valid (h : Hit c .TemplateEscapeSequence ds rest xs) : Good ds rest := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesTemplateEscapeSequence at m
  simp only [rulesTemplateEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · obtain ⟨_,_,last⟩ := b.only
    obtain ⟨_,rfl,d,_⟩ := character last
    obtain ⟨_,n,x,u⟩ := specialExcludes d
    exact .character n x u
  · obtain ⟨_,_,rfl,_,more⟩ := b.chars
    obtain ⟨rfl,_,look⟩ := more.finalLook
    exact .zero look
  · obtain ⟨_,_,last⟩ := b.only
    obtain ⟨x,mx,y,my,rfl,_⟩ := hexEscape last
    exact .fixed (.inl rfl) (by simp [HexRun,Hex,mx,my]) rfl
  · obtain ⟨_,_,last⟩ := b.only
    obtain ⟨r,m,_,t⟩ := last.row
    change r ∈ rulesUnicodeEscapeSequence at m
    rcases List.mem_cons.mp m with rfl|k
    · obtain ⟨_,_,rfl,_,part⟩ := t.chars
      obtain ⟨_,_,d⟩ := part.only
      obtain ⟨hex,count⟩ := fourDigits d
      exact .fixed (.inr rfl) hex count
    · cases List.mem_singleton.mp k
      obtain ⟨_,_,rfl,_,part⟩ := t.chars
      obtain ⟨_,_,_,_,rfl,_,sub,tail⟩ := part.call
      obtain ⟨ne,hex,_,ok⟩ := pointOK sub
      obtain ⟨rfl,_⟩ := tail.raw.bare
      exact .braced ne hex ok

private theorem no_brace (hex : HexRun ds) (count : ds.length = limit 117) :
    ∀ r y, ds ++ r ≠ 123 :: y := by
  intro r y eq
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have := (hex d (.head _)).notBrace.1
    exact this (List.cons.inj eq).1

/-- A completed TemplateEscapeSequence and a NotEscapeSequence can
never start in the same position of the same input. Their end positions
are not assumed to coincide. -/
theorem excluded (p : Hit c .TemplateEscapeSequence ds r xs)
    (q : Hit c .NotEscapeSequence es s ys) (eq : ds ++ r = es ++ s) : False := by
  have a := valid p
  have b := malformed q
  cases a <;> cases b <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
  all_goals try omega
  case zero.zero =>
    rename_i look d mem
    rw [eq.2,hasDecimal mem s] at look
    contradiction
  case fixed.short =>
    rename_i _ _ _ hex count _ _ _ small split _
    obtain ⟨rfl,shared⟩ := eq
    have := completeHex hex split shared.symm
    omega
  case fixed.braced =>
    rename_i _ _ _ hex count _ _ _
    obtain ⟨rfl,shared⟩ := eq
    exact no_brace hex count _ _ shared
  case braced.short =>
    rename_i _ _ _ _ _ _ _ _ _ open_
    obtain ⟨rfl,shared⟩ := eq
    exact open_ rfl (by rw [←shared];rfl)
  case braced.braced =>
    rename_i _ ne hex ok _ split bad
    have shared := eq.2.2
    rw [List.append_assoc] at shared
    have before := beforeHex (s := 125 :: r) hex (by rfl)
    obtain ⟨rfl,rfl⟩ := before.unique split shared
    rcases bad with empty|high|notClosed
    · exact ne empty
    · omega
    · exact notClosed rfl

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
