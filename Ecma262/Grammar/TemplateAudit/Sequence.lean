module

public import Ecma262.Grammar.TemplateAudit.Character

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

def join (a b : Option Units) : Option Units := do return (← a) ++ (← b)

/-- All template characters paired with their original lexical lookahead.
The empty alternative is the omission of TemplateCharacters. -/
inductive Sequence (c : Config) : List Nat → List Nat → List Node → Option Units → Prop where
  | empty : Sequence c [] s [] (some [])
  | cons (read : Hit c .TemplateCharacter a (b ++ s) children)
      (meaning : Character a (b ++ s) v)
      (value : Decodes (make .TemplateCharacter clear a children) v)
      (more : Sequence c b s tail u) :
      Sequence c (a ++ b) s [make .TemplateCharacters clear (a ++ b)
        (make .TemplateCharacter clear a children :: tail)] (join v u)

theorem sequence (h : Hit c .TemplateCharacters ds rest xs) :
    ∃ v, Sequence c ds rest [make .TemplateCharacters clear ds xs] v := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨r,m,_,row⟩ := h.row
    change r ∈ rulesTemplateCharacters at m
    cases List.mem_singleton.mp m
    obtain ⟨a,b,sub,tail,rfl,rfl,first,next⟩ := row.call
    obtain ⟨v,meaning,value⟩ := character first
    rcases next.opt with absent|present
    · obtain ⟨rfl,rfl⟩ := absent.raw.done
      exact ⟨_,.cons first meaning value .empty⟩
    · obtain ⟨_,rfl,more⟩ := present.only
      have positive := List.length_pos_iff.mpr (templatePositive c first)
      rw [List.length_append] at eq
      obtain ⟨_,ok⟩ := ih b.length (by omega) more rfl
      exact ⟨_,.cons first meaning value ok⟩

private theorem singleton (a : Decodes x v) :
    Decodes (make .TemplateCharacters clear ds [x]) (join v (some [])) := by
  constructor
  · change (do return (← [cookedUnits x].mapM id).flatten) = _
    rw [a.cooked]
    cases v <;> simp [join]
  · change (false || (x.contains .NotEscapeSequence || false)) = _
    rw [a.invalid]
    cases v <;> rfl

private theorem pair (a : Decodes x v) (b : Decodes y u) :
    Decodes (make .TemplateCharacters clear ds [x,y]) (join v u) := by
  constructor
  · change (do return (← [cookedUnits x,cookedUnits y].mapM id).flatten) = _
    rw [a.cooked,b.cooked]
    cases v <;> cases u <;> simp [join]
  · change (false || (x.contains .NotEscapeSequence || (y.contains .NotEscapeSequence || false))) = _
    rw [a.invalid,b.invalid]
    cases v <;> cases u <;> rfl

theorem Sequence.decodes (h : Sequence c ds rest xs v) : ∀ x ∈ xs, Decodes x v := by
  induction h with
  | empty => simp
  | cons _ _ value more ih =>
    intro x m
    cases List.mem_singleton.mp m
    cases more with
    | empty => exact singleton value
    | cons => exact pair value (ih _ (.head _))

/-- CRLF and CR each represent a single LF. Other points, including
U+2028, U+2029 and isolated surrogates, pass through unchanged. -/
inductive Lines : Source → Source → Prop
  | nil : Lines [] []
  | crlf (tail : Lines a b) : Lines (13 :: 10 :: a) (10 :: b)
  | cr (alone : a.head? ≠ some 10) (tail : Lines a b) : Lines (13 :: a) (10 :: b)
  | ordinary (different : p ≠ 13) (tail : Lines a b) : Lines (p :: a) (p :: b)

theorem normalized (ps : Source) :
    ∃ norm, Lines ps norm ∧ rawUnits ps = norm.flatMap UTF16.encode := by
  match ps with
  | [] => exact ⟨_,.nil,rfl⟩
  | [p] =>
    by_cases cr : p = 13
    · subst p; exact ⟨_,.cr (by decide) .nil,rfl⟩
    · have ne : p.val ≠ 13 := fun e => cr (Fin.ext e)
      exact ⟨_,.ordinary cr .nil,by simp [rawUnits,normalizeLines,ne]⟩
  | p::q::ps =>
    obtain ⟨u,proof,eq⟩ := normalized (q::ps)
    by_cases cr : p = 13
    · subst p
      by_cases lf : q = 10
      · subst q
        obtain ⟨a,b,e⟩ := normalized ps
        exact ⟨_,.crlf b,congrArg (fun us => (10 : Unit16) :: us) e⟩
      · have neq : q.val ≠ 10 := fun e => lf (Fin.ext e)
        refine ⟨_,.cr (by simpa) proof,?_⟩
        change 10 :: normalizeLines true (q :: ps) = 10 :: u.flatMap UTF16.encode
        rw [← eq]
        simp [rawUnits,normalizeLines,neq]
    · have ne : p.val ≠ 13 := fun e => cr (Fin.ext e)
      refine ⟨_,.ordinary cr proof,?_⟩
      rw [List.flatMap_cons,←eq,rawUnits,normalizeLines,ite_eq_right ne]
      rfl
termination_by ps.length

theorem raw_text (ds : List Nat) :
    rawText (make k clear ds xs) = rawUnits (ds.map point) := by
  rw [rawText,make,Node.span,tokens]
  generalize ds.map point = ps
  simp [input,List.flatMap_map]

end Ecma262.Grammar.TemplateAudit
