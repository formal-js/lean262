module

public import Ecma262.Grammar.TokenAudit.FastString.Language

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq fixed singleton)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {src rest : Source} {p q : CodePoint} {nt : NT} {body : List Atom}

private theorem row (r : ⟨[],body,.always⟩ ∈ productions c nt) (read : Reads c body src rest) :
    lexical c nt src rest := by
  obtain ⟨part,h⟩ := TriviaAudit.suffix read
  exact Notation.alternative_iff.mpr ⟨_,input part,r,by rw [h]; exact List.map_append,rfl,read,rfl⟩

private def excluded (q : CodePoint) := [[q.val],[92],[10],[13],[8232],[8233]]
private def pieces (q : CodePoint) : List Rule := [
  ⟨[],[.call .SourceCharacter []],.exclude (excluded q)⟩,
  ⟨[],[.chars [8232]],.always⟩,
  ⟨[],[.chars [8233]],.always⟩,
  ⟨[],[.chars [92],.call .EscapeSequence []],.always⟩,
  ⟨[],[.call .LineContinuation []],.always⟩]

private theorem source : lexical c .SourceCharacter (p::src) rest ↔ src = rest := by
  constructor
  · intro h
    obtain ⟨d⟩ := (singleton (body := [.char .any]) rfl).mp h
    generalize eq : input (p::src) = ts at d
    cases d with | char _ next => cases next; exact Notation.input_inj (List.cons.inj eq).2
  · rintro rfl
    exact (singleton (body := [.char .any]) rfl).mpr ⟨.char rfl .done⟩

theorem character (quote : Quote q) : lexical c (charNT q) (p::src) rest ↔
    ([p.val] ∉ excluded q ∧ src = rest) ∨
    (p = 8232 ∧ src = rest) ∨ (p = 8233 ∧ src = rest) ∨
    (p = 92 ∧ (lexical c .EscapeSequence src rest ∨ lexical c .LineTerminatorSequence src rest)) := by
  have rules : productions c (charNT q) = pieces q := by rcases quote with rfl|rfl <;> rfl
  constructor
  · intro h
    obtain ⟨r,part,m,eq,_,read,check⟩ := Notation.alternative_iff.mp h
    rw [rules] at m
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · have same := source.mp read
      subst rest
      have span : part = input [p] := List.append_cancel_right eq.symm
      subst part
      exact .inl ⟨by simpa [Condition.holds,spelling,input] using check,rfl⟩
    · exact .inr (.inl (List.cons.inj ((fixed [8232]).mp read)))
    · exact .inr (.inr (.inl (List.cons.inj ((fixed [8233]).mp read))))
    · obtain ⟨_,slash,next⟩ := (seq _).mp read
      obtain ⟨rfl,rfl⟩ := List.cons.inj ((fixed [92]).mp slash)
      exact .inr (.inr (.inr ⟨rfl,.inl next⟩))
    · obtain ⟨_,slash,next⟩ := (seq _).mp ((singleton (body := [.chars [92],
        .call .LineTerminatorSequence []]) rfl).mp read)
      obtain ⟨rfl,rfl⟩ := List.cons.inj ((fixed [92]).mp slash)
      exact .inr (.inr (.inr ⟨rfl,.inr next⟩))
  · rintro (⟨good,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,read|read⟩)
    · exact Notation.alternative_iff.mpr ⟨⟨[],[.call .SourceCharacter []],.exclude (excluded q)⟩,
        input [p],by rw [rules]; exact .head _,rfl,rfl,source.mpr rfl,
        by simpa [Condition.holds,input,spelling] using good⟩
    · exact row (by rw [rules]; exact .tail _ (.head _)) ((fixed [8232]).mpr rfl)
    · exact row (by rw [rules]; exact .tail _ (.tail _ (.head _))) ((fixed [8233]).mpr rfl)
    · apply row (body := [.chars [92],.call .EscapeSequence []])
        (by rw [rules]; exact .tail _ (.tail _ (.tail _ (.head _))))
      exact (seq _).mpr ⟨_,(fixed [92]).mpr rfl,read⟩
    · apply row (body := [.call .LineContinuation []])
        (by rw [rules]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      exact (singleton (body := [.chars [92],.call .LineTerminatorSequence []]) rfl).mpr
        ((seq _).mpr ⟨_,(fixed [92]).mpr rfl,read⟩)

theorem bare (quote : Quote q) (plain : p ≠ 92) :
    lexical c (charNT q) (p::src) rest ↔
    p ≠ q ∧ p ≠ 10 ∧ p ≠ 13 ∧ src = rest := by
  rw [character quote]
  have diff (x y : CodePoint) : x.val = y.val ↔ x = y := Fin.ext_iff.symm
  have ne (n : CodePoint) (h : p ≠ n) : p.val ≠ n.val := mt (diff p n).mp h
  by_cases ls : p = 8232
  · subst p; rcases quote with rfl|rfl <;> simp [excluded]
  by_cases ps : p = 8233
  · subst p; rcases quote with rfl|rfl <;> simp [excluded]
  have nl : p.val ≠ 8232 := ne _ ls
  have np : p.val ≠ 8233 := ne _ ps
  have ns : p.val ≠ 92 := ne _ plain
  have lf : p.val = 10 ↔ p = 10 := diff _ 10
  have cr : p.val = 13 ↔ p = 13 := diff _ 13
  simp [excluded,nl,np,ns,lf,cr,ls,ps,plain,diff p q,and_assoc]

theorem escaped (quote : Quote q) :
    lexical c (charNT q) (92::src) rest ↔
      lexical c .EscapeSequence src rest ∨ lexical c .LineTerminatorSequence src rest := by
  rw [character quote]
  simp [excluded,show (92 : CodePoint).val = 92 by rfl]

end Ecma262.Grammar.TokenAudit.FastString
