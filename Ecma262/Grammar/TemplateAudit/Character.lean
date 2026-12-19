module

public import Ecma262.Grammar.TemplateAudit.Escape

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

/-- Five LineTerminatorSequence productions. The lookahead after a
single CR excludes splitting CRLF into two TemplateCharacters. -/
inductive Break : List Nat → List Nat → Units → Prop
  | lf : Break [10] s [10]
  | cr (alone : s.head? ≠ some 10) : Break [13] s [10]
  | crlf : Break [13,10] s [10]
  | ls : Break [8232] s [8232]
  | ps : Break [8233] s [8233]

theorem line_break (h : Hit c .LineTerminatorSequence ds rest xs) :
    ∃ us, Break ds rest us ∧ rawText (make .TemplateCharacter clear ds ys) = us := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesLineTerminatorSequence at m
  simp only [rulesLineTerminatorSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨rfl,_⟩ := d.raw.bare
    exact ⟨_,.lf,rfl⟩
  · obtain ⟨_,_,rfl,_,t⟩ := d.chars
    obtain ⟨rfl,_,ok⟩ := t.finalLook
    refine ⟨_,.cr ?_,rfl⟩
    cases rest with
    | nil => simp
    | cons n s => intro e; cases Option.some.inj e; contradiction
  · obtain ⟨rfl,_⟩ := d.raw.bare
    exact ⟨_,.ls,rfl⟩
  · obtain ⟨rfl,_⟩ := d.raw.bare
    exact ⟨_,.ps,rfl⟩
  · obtain ⟨_,_,rfl,_,t⟩ := d.chars
    obtain ⟨rfl,_⟩ := t.raw.bare
    exact ⟨_,.crlf,rfl⟩

/-- Source spelling, exact lookahead suffix and TV before the String
length check. A failed escape records the reason for failure, including
the termination condition for its maximal sequence of hex digits. -/
inductive Character : List Nat → List Nat → Option Units → Prop where
  | dollar (stop : s.head? ≠ some 123) : Character [36] s (some [36])
  | escaped (spell : Escape a s p) : Character (92::a) s (some (UTF16.encode p))
  | invalid (spell : Bad a s nodes) : Character (92::a) s none
  | continuation (br : Break a s u) : Character (92::a) s (some [])
  | newline (br : Break a s u) : Character a s (some u)
  | ordinary {p : CodePoint} (good : p.val ∉ [96,92,36,10,13,8232,8233]) :
      Character [p.val] s (some (UTF16.encode p))

structure Decodes (n : Node) (value : Option Units) : Prop where
  cooked : cookedUnits n = value
  invalid : n.contains .NotEscapeSequence = value.isNone

private theorem one_clean (h : x.contains .NotEscapeSequence = false) :
    (make .TemplateCharacter clear ds [x]).contains .NotEscapeSequence = false := by
  change (false || (x.contains .NotEscapeSequence || false)) = _
  simp [h]

theorem character (h : Hit c .TemplateCharacter ds rest xs) :
    ∃ v, Character ds rest v ∧ Decodes (make .TemplateCharacter clear ds xs) v := by
  obtain ⟨r,m,check,b⟩ := h.row
  change r ∈ rulesTemplateCharacter at m
  simp only [rulesTemplateCharacter,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨rfl,rfl,look⟩ := t.finalLook
    refine ⟨_,.dollar ?_,rfl,rfl⟩
    cases rest with
    | nil => simp
    | cons n s => intro e; cases Option.some.inj e; contradiction
  · obtain ⟨a,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨sub,rfl,p⟩ := t.only
    obtain ⟨q,ok,sv⟩ := escape p
    refine ⟨_,.escaped ok,sv,?_⟩
    change (false || (false || ((make .TemplateEscapeSequence clear a sub).contains
      .NotEscapeSequence || false))) = false
    rw [no_invalid p (by decide)]; rfl
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,rfl,p⟩ := t.only
    exact ⟨_,.invalid (malformed p),rfl,rfl⟩
  · obtain ⟨_,rfl,p⟩ := b.only
    have clean := no_invalid p (by decide)
    obtain ⟨r,m,_,g⟩ := p.row
    change r ∈ rulesLineContinuation at m
    cases List.mem_singleton.mp m
    obtain ⟨_,_,rfl,_,t⟩ := g.chars
    obtain ⟨_,_,l⟩ := t.only
    obtain ⟨_,br,_⟩ := line_break (ys := []) l
    exact ⟨_,.continuation br,rfl,one_clean clean⟩
  · obtain ⟨sub,rfl,p⟩ := b.only
    obtain ⟨u,br,raw⟩ := line_break (ys := [make .LineTerminatorSequence clear ds sub]) p
    exact ⟨_,.newline br,congrArg some raw,one_clean (no_invalid p (by decide))⟩
  · obtain ⟨_,rfl,p⟩ := b.only
    obtain ⟨d,rfl,rfl⟩ := p.source
    have ok : d ∉ [96,92,36,10,13,8232,8233] := by
      simpa [Condition.holds] using check
    let q : CodePoint := ⟨d,bound p (.head _)⟩
    refine ⟨_,.ordinary (p := q) ok,?_,one_clean (no_invalid p (by decide))⟩
    change (do let [n] := (make .TemplateCharacter clear [d] [unit .SourceCharacter d]).text | none
               return UTF16.encode (← asPoint n)) = _
    rw [unit,text h]
    change Option.bind (asPoint q.val) _ = _
    rw [asPoint_val];rfl

end Ecma262.Grammar.TemplateAudit
