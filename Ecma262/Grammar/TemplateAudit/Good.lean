module

public import Ecma262.Runtime.SourceAgreement.Localization.Template
public import Ecma262.Grammar.Template
public import Ecma262.Grammar.LexicalAudit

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

/-- Only lexical descendants of the successful escape, source and line
alternatives. Neither Annex B nor a nested HexDigits can introduce a
NotEscapeSequence into them. -/
private def safe : NT → Bool
  | .TemplateEscapeSequence | .CharacterEscapeSequence | .HexEscapeSequence
  | .UnicodeEscapeSequence | .SingleEscapeCharacter | .NonEscapeCharacter
  | .SourceCharacter | .LineTerminatorSequence | .LineContinuation
  | .HexDigit | .Hex4Digits | .CodePoint | .HexDigits | .NumericLiteralSeparator => true
  | _ => false

private def supported : Atom → Bool
  | .call nt _ => safe nt
  | .opt a => supported a
  | .token .. => false
  | _ => true

private theorem closure (nt : NT) (c : Config) :
    (!safe nt || (productions c nt).all fun r => r.rhs.all supported) = true := by
  cases nt <;> rfl

private theorem no_bad (h : safe k = true) : (some k == some NT.NotEscapeSequence) = false := by
  cases k <;> first | rfl | contradiction

private def Clean (xs : List Node) := ∀ x ∈ xs, x.contains .NotEscapeSequence = false

private theorem cons (h : x.contains .NotEscapeSequence = false) (t : Clean xs) :
    Clean (x::xs) := List.forall_mem_cons.mpr ⟨h,t⟩

private theorem children (h : Clean xs) :
    (Node.foldChildren (α := Bool)
      (fun node below => node.symbol == some NT.NotEscapeSequence || below.any id) xs).any id =
      false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [Node.foldChildren,List.any_cons,ih b]
    exact Bool.or_false _ |>.trans a

private theorem prod (a : safe k = true) (h : Clean xs) (ts : Stream) (ρ : Env) :
    (Node.production k ts ρ xs).contains .NotEscapeSequence = false := by
  rw [Node.contains,Node.fold,Node.symbol,children h,no_bad a]; rfl

private theorem cons_supported : (a::as).all supported ↔ supported a ∧ as.all supported := by simp

private theorem forest (d : Derivation c (productions c) env body sourceInput finish)
    (ok : body.all supported) : Clean d.forest := by
  induction d with
  | done => simp [Clean,Derivation.forest]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact cons rfl (ih (cons_supported.mp ok).2)
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (cons_supported.mp ok).2
  | take _ ih => exact ih (cons_supported.mpr (cons_supported.mp ok))
  | @call nt r _ _ _ _ _ _ rule _ _ _ _ inside next =>
    obtain ⟨a,b⟩ := cons_supported.mp ok
    change safe nt = true at a
    have all := closure nt c
    rw [a] at all
    exact cons (prod a (inside (List.all_eq_true.mp all _ rule)) _ _) (next b)
  | token _ _ _ _ =>
    have := (cons_supported.mp ok).1
    contradiction

theorem no_invalid (h : Hit c k ds rest xs)
    (good : k ∈ [NT.TemplateEscapeSequence,.LineContinuation,.LineTerminatorSequence,.SourceCharacter]) :
    (make k clear ds xs).contains .NotEscapeSequence = false := by
  have a : safe k = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at good
    rcases good with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨_,_,_,_,_,mem,_,_,d,rfl⟩ := h
  have all := closure k c
  rw [a] at all
  exact prod a (forest d (List.all_eq_true.mp all _ mem)) _ _

theorem text (h : Hit c k ds rest xs) : (make k clear ds xs).text = ds := by
  obtain ⟨a,_,rfl,_⟩ := h
  rw [make,Numerals.spelling,Node.text,Node.span,Notation.spelling_input]

theorem bound (h : Hit c k ds rest xs) {n : Nat} (mem : n ∈ ds) : n < 1114112 := by
  obtain ⟨a,_,rfl,_⟩ := h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact p.isLt

theorem point_of {p : CodePoint} : point p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)

theorem hit_unicode (h : Hit c .UnicodeEscapeSequence ds rest xs) :
    ∃ digits p, ((ds = 117 :: digits ∧ digits.length = 4) ∨
      ds = 117 :: 123 :: (digits ++ [125])) ∧ unicodeEscape ds = some p ∧
      p.val = numeralValue 16 digits := by
  obtain ⟨a,b,rfl,rfl,r,mem,en,cond,d,eq⟩ := h
  have lic : lexical c .UnicodeEscapeSequence (a ++ b) b := by
    unfold lexical
    rw [show input (a ++ b) = input a ++ input b from List.map_append]
    exact ⟨Derivation.call (part := input a) (ts := input b) mem en d cond .done⟩
  exact LexicalAudit.unicodeEscape_value lic rfl

end Ecma262.Grammar.TemplateAudit
