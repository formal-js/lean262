module

public import Ecma262.Grammar.LexicalDeterminism
public import Ecma262.Grammar.Notation.Alphabet
public import Ecma262.Grammar.RegExpLiteral

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism

open Notation
set_option maxRecDepth 8192

/-- A literal token spells the body between its leading slash and the
last slash. This mathematical test compares code points, without parsing
or interpreting the body as a regular expression. -/
def Spells (t : Token) (body flags : Source) : Prop :=
  t.text = 47 :: (body ++ 47 :: flags) ∧ body ≠ [] ∧ 47 ∉ flags

private theorem lastSlash (x y a b : Source) (left : 47 ∉ a) (right : 47 ∉ b)
    (eq : x ++ 47 :: a = y ++ 47 :: b) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using eq
    | cons z zs =>
      have e := (List.cons.inj eq).2
      simp [e] at left
  | cons z zs ih =>
    cases y with
    | nil =>
      have e := (List.cons.inj eq).2
      simp [←e] at right
    | cons q qs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih qs tail
      exact ⟨rfl,rfl⟩

private def flagAtom : Atom → Bool
  | .chars xs => !xs.contains 47
  | .char k => !k.accepts 47
  | .call nt _ => [NT.RegularExpressionFlags,.IdentifierPartChar,.UnicodeIDContinue].contains nt
  | _ => false

private theorem flag_rule (ok : flagAtom (.call nt args) = true) (mem : r ∈ productions c nt) :
    r.rhs.all flagAtom = true := by
  simp only [flagAtom,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl <;> exact List.all_eq_true.mp
    (show (productions c _).all (fun r => r.rhs.all flagAtom) = true from rfl) _ mem

private theorem no_slash (d : Derivation c (productions c) ρ body ts rest)
    (ok : body.all flagAtom = true) : (47 : Nat) ∉ spelling (d.forest.flatMap Node.span) := by
  induction d with
  | done => simp [Derivation.forest,spelling]
  | word | token | noLT | look | skip | take => simp [flagAtom] at ok
  | @chars _ _ _ _ _ ps eq _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [←eq] at head
    simp [flagAtom] at head
    have recu := ih tail
    simp [Derivation.forest,Node.span,spelling,input,List.flatMap_map] at recu ⊢
    exact ⟨fun x m e => head x m e.symm,recu⟩
  | @char _ _ _ k _ p h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ne : p.val ≠ 47 := by
      intro eq
      have : p = 47 := Fin.ext eq
      subst p
      simp [flagAtom,h] at head
    simpa [Derivation.forest,Node.span,spelling,input,Ne.symm ne] using ih tail
  | call mem _ sub _ _ first second =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have a := first (flag_rule head mem)
    have b := second tail
    rw [show sub.forest.flatMap Node.span = _ from
      List.append_cancel_right sub.forest_span] at a
    simp [Derivation.forest,Node.span,spelling] at a b ⊢
    exact ⟨a,b⟩

private def consuming : List Atom → Bool
  | .call nt _ :: _ =>
      [NT.RegularExpressionBody,.RegularExpressionFirstChar,.RegularExpressionNonTerminator,
       .RegularExpressionBackslashSequence,.RegularExpressionClass,.SourceCharacter].contains nt
  | .chars text :: _ => !text.isEmpty
  | .char _ :: _ => true
  | _ => false

private theorem consuming_rule (ok : consuming (.call nt args :: rest) = true)
    (member : r ∈ productions c nt) : consuming r.rhs = true := by
  simp only [consuming,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> exact List.all_eq_true.mp
    (show (productions c _).all (fun r => consuming r.rhs) = true from rfl) _ member

private theorem consumesPoints (d : Derivation c (productions c) ρ body ts rest)
    (ok : consuming body = true) : rest.length < ts.length := by
  induction d with
  | @chars _ _ _ _ _ ps eq next _ =>
    obtain ⟨other,h⟩ := next.suffix
    cases ps with
    | nil => rw [←eq] at ok; contradiction
    | cons => simp [h,input]; omega
  | char _ next _ =>
    obtain ⟨other,h⟩ := next.suffix
    simp only [h,List.length_cons,List.length_append]
    omega
  | call mem _ _ _ next first _ =>
    have inner := first (consuming_rule ok mem)
    obtain ⟨other,h⟩ := next.suffix
    simp only [h,List.length_append] at inner
    simp only [h,List.length_append]
    omega
  | done | word | noLT | look | skip | take | token => contradiction

private theorem pieces (d : Derivation c (productions c) ρ
    [.chars [47],.call .RegularExpressionBody [],.chars [47],.call .RegularExpressionFlags []] ts []) :
    ∃ b f e v xs ys, ts = input (47 :: (b ++ 47 :: f)) ∧ 47 ∉ f ∧ b ≠ [] ∧
      d.forest = [.terminal (input [47]),.production .RegularExpressionBody (input b) e xs,
        .terminal (input [47]),.production .RegularExpressionFlags (input f) v ys] := by
  cases d with
  | chars p more =>
    cases (Ecma262.Grammar.source_eq_slash _) p
    cases more with
    | call mem _ sub _ next =>
      have ok := alphabet_rule mem
      obtain ⟨b,bEq⟩ := points_only sub ok
      have left := List.append_cancel_right bEq
      have positive := consumesPoints sub
        (consuming_rule (nt := .RegularExpressionBody) (args := []) (rest := []) rfl mem)
      have nonempty : b ≠ [] := by
        intro empty
        rw [left,empty] at positive
        exact (Nat.lt_irrefl _ positive)
      cases next with
      | chars q right =>
        cases (Ecma262.Grammar.source_eq_slash _) q
        cases right with
        | call mem _ flagtree _ done =>
          cases done
          have ok := alphabet_rule mem
          obtain ⟨f,fEq⟩ := points_only flagtree ok
          have flags := List.append_cancel_right fEq
          have good := no_slash flagtree (flag_rule (nt := .RegularExpressionFlags) (args := []) rfl mem)
          rw [List.append_cancel_right flagtree.forest_span,flags,spelling_input] at good
          refine ⟨b,f,bindArgs c ρ [],bindArgs c ρ [],sub.forest,flagtree.forest,?_,?_,nonempty,?_⟩
          · simp [left,flags,input]
          · intro h
            exact good (List.mem_map_of_mem (f := Fin.val) h)
          · simp only [Derivation.forest,left,flags]

/-- The generated lexical derivation supplies the actual body and flags.
Flags cannot contain any further slash, even with Unicode IdentifierPartChar. -/
theorem literal_iff (t : Token) (d : Derivation c (productions c) ρ
    [.call .RegularExpressionLiteral args] (input t.text) []) (body flags : Source) :
    RegExp.literalText (.token .RegularExpressionLiteral t d.forest) = some (body,flags) ↔
      Spells t body flags := by
  generalize eq : input t.text = ts at d
  cases d with
  | @call _ rule _ _ _ _ _ _ mem _ sub _ next =>
    cases next
    change rule ∈ rulesRegularExpressionLiteral at mem
    rw [rulesRegularExpressionLiteral,List.mem_singleton] at mem
    subst rule
    obtain ⟨b,f,e,v,xs,ys,parts,good,_,children⟩ := pieces sub
    have text := congrArg sourceText (eq.trans parts)
    simp only [Ecma262.Grammar.sourceText_input] at text
    rw [List.append_nil] at parts
    simp only [Derivation.forest,children,RegExp.literalText,RegExp.lexicalLiteralText,
      Node.span,parts,Ecma262.Grammar.sourceText_input,text]
    simp [guard,Spells,text]
    constructor
    · split
      · intro bad; contradiction
      · rename_i nonempty
        intro match'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj match')
        exact ⟨rfl,nonempty,good⟩
    · rintro ⟨eq,nonempty,noSlash⟩
      obtain ⟨rfl,rfl⟩ := lastSlash _ _ _ _ good noSlash eq
      rw [ite_eq_right nonempty]
      rfl

private def noSlashStart : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NoSubstitutionTemplate,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .StringLiteral,.TemplateHead,.TemplateMiddle,.TemplateTail,.UnicodeIDStart]

private theorem closed (c : Config) : ParseFailure.Closed c noSlashStart 47 := by rfl

open LexicalAudit

theorem token_kind (ok : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input t.text) [])
    (spells : Spells t body flags) : nt = .RegularExpressionLiteral := by
  apply Classical.byContradiction
  intro ne
  have member : nt ∈ noSlashStart := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  rw [spells.1] at d
  exact ParseFailure.Closed.noStart (closed c) d (List.contains_iff_mem.mpr member)
    (t := ⟨[47],false,[]⟩) (tail := input (body ++ 47 :: flags)) (suffix := []) rfl rfl

private def notLongSlash : Atom → Bool
  | .word (47 :: xs) => xs.length ≤ 1
  | .opt a => notLongSlash a
  | _ => true

private def verified (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all notLongSlash

set_option maxHeartbeats 2000000 in
private theorem verify (c : Config) : verified c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

def literalAtom (a : Atom) := syntaxAtoms a && notLongSlash a

theorem literal_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all literalAtom = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp (verify c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  have ok := (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1
  exact List.all_eq_true.mpr fun a h => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp ok a h,List.all_eq_true.mp (List.all_eq_true.mp checks _ member) _ h⟩

theorem word_excluded (ok : literalAtom (.word text) = true) (word : t.text.map Fin.val = text) :
    ¬Spells t body flags := by
  rintro ⟨eq,nonempty,_⟩
  subst text
  have h := (Bool.and_eq_true_iff.mp ok).2
  rw [eq] at h
  cases body with
  | nil => contradiction
  | cons p ps =>
    change decide ((List.map Fin.val (p :: (ps ++ 47 :: flags))).length ≤ 1) = true at h
    simp at h

/-- The lexical production itself guarantees both spans exist. A real
regular expression body consumes at least one code point. -/
theorem literal_total (t : Token) (d : Derivation c (productions c) ρ
    [.call .RegularExpressionLiteral args] (input t.text) []) :
    ∃ b f, RegExp.literalText (.token .RegularExpressionLiteral t d.forest) = some (b,f) := by
  simp only [literal_iff t d]
  generalize eq : input t.text = ts at d
  cases d with
  | @call _ rule _ _ _ _ _ _ mem _ sub _ next =>
    cases next
    change rule ∈ rulesRegularExpressionLiteral at mem
    rw [rulesRegularExpressionLiteral,List.mem_singleton] at mem
    subst rule
    obtain ⟨b,f,_,_,_,_,parts,good,nonempty,_⟩ := pieces sub
    have text := congrArg sourceText (eq.trans parts)
    simp only [Ecma262.Grammar.sourceText_input] at text
    exact ⟨b,f,text,nonempty,good⟩

end Ecma262.Grammar.LexicalDeterminism
