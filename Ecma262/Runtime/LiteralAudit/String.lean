module

public import Ecma262.Runtime.LiteralAudit.Escape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals
open SourceAgreement.Localization.Quoted

def delimiter (single : Bool) := if single then 39 else 34

/-- The lexical subderivation retains its suffix. In particular a
one-digit escape may be disallowed by the next character. -/
inductive CharacterMeaning (c : Config) (single : Bool) (rest : List Nat) :
    List Nat → Units → Prop
  | plain (p : CodePoint) (ok : p.val ≠ delimiter single ∧ p.val ≠ 92 ∧
      p.val ≠ 10 ∧ p.val ≠ 13) : CharacterMeaning c single rest [p.val] (UTF16.encode p)
  | escaped (read : Hit c .EscapeSequence ds rest xs) (sv : EscapeMeaning ds p) :
      CharacterMeaning c single rest (92 :: ds) (UTF16.encode p)
  | continuation (read : Hit c .LineContinuation ds rest xs) :
      CharacterMeaning c single rest ds []

inductive Characters (c : Config) (single : Bool) (rest : List Nat) :
    List Nat → Units → Prop
  | nil : Characters c single rest [] []
  | cons (head : CharacterMeaning c single (b ++ rest) a u)
      (tail : Characters c single rest b v) : Characters c single rest (a ++ b) (u ++ v)

inductive StringMeaning (c : Config) : List Nat → Units → Prop
  | quoted (single : Bool) (sv : Characters c single [delimiter single] ds u) :
      StringMeaning c (delimiter single :: (ds ++ [delimiter single])) u

variable {ds rest : List Nat} {c : Config} {xs : List Node} {single : Bool}

theorem character_value (h : Hit c (stringElem single) ds rest xs) :
    ∃ u, CharacterMeaning c single rest ds u ∧
      characterSV (make (stringElem single) Lexical.clear ds xs) = some u := by
  obtain ⟨r,m,check,b⟩ := h.row
  have rows : productions c (stringElem single) = [
      ⟨[],[.call .SourceCharacter []],.exclude
        ([[delimiter single]] ++ [[92]] ++ [[10],[13],[8232],[8233]])⟩,
      ⟨[],[.chars [8232]],.always⟩,⟨[],[.chars [8233]],.always⟩,
      ⟨[],[.chars [92],.call .EscapeSequence []],.always⟩,
      ⟨[],[.call .LineContinuation []],.always⟩] := by cases single <;> rfl
  rw [rows] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,rfl,last⟩ := b.only
    obtain ⟨d,rfl,rfl⟩ := last.source
    have bound := point_bound h
    simp [Condition.holds] at check
    refine ⟨_,.plain ⟨d,bound⟩ (by dsimp;omega),?_⟩
    have spelling := text h.read
    change (make (stringElem single) Lexical.clear _
      [make .SourceCharacter Lexical.clear _ _]).text = [d] at spelling
    unfold characterSV
    simp only [show (make (stringElem single) Lexical.clear [d]
      [make .SourceCharacter Lexical.clear [d] [literal [d]]]).children =
      [make .SourceCharacter Lexical.clear [d] [literal [d]]] from rfl,spelling]
    simp [asPoint,bound]
    rfl
  · obtain ⟨rfl,rfl⟩ := b.raw.bare
    exact ⟨_,.plain 8232 (by cases single <;> decide),rfl⟩
  · obtain ⟨rfl,rfl⟩ := b.raw.bare
    exact ⟨_,.plain 8233 (by cases single <;> decide),rfl⟩
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,rfl,last⟩ := t.only
    obtain ⟨p,meaning,sv⟩ := escape last
    exact ⟨_,.escaped last meaning,sv⟩
  · obtain ⟨_,rfl,last⟩ := b.only
    exact ⟨_,.continuation last,rfl⟩

theorem characters (h : Hit c (stringList single) ds rest xs) :
    ∃ u, Characters c single rest ds u ∧
      stringUnits (make (stringList single) Lexical.clear ds xs) = some u := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨r,m,_,b⟩ := h.row
    have rules : Quoted.Repeats c (stringList single) (stringElem single) := by cases single <;> rfl
    rw [rules,List.mem_singleton] at m
    subst r
    obtain ⟨a,tailds,nodes,_,rfl,rfl,first,next⟩ := b.call
    have pos := List.length_pos_iff.mpr (stringPositive c single first)
    obtain ⟨u,head,sv⟩ := character_value first
    have unit : stringUnits (make (stringElem single) Lexical.clear a nodes) = some u := by
      cases single <;> exact sv
    rcases next.opt with last|more
    · obtain ⟨rfl,rfl⟩ := last.raw.done
      refine ⟨_,.cons head .nil,?_⟩
      cases single <;> change (do
        let us ← [stringUnits (make (stringElem _) Lexical.clear a nodes)].mapM id
        return us.flatten) = _
      all_goals simp [unit]
    obtain ⟨ys,rfl,sub⟩ := more.only
    rw [List.length_append] at eq
    obtain ⟨v,tail,result⟩ := ih tailds.length (by omega) sub rfl
    refine ⟨_,.cons head tail,?_⟩
    cases single <;> change (do
      let us ← [stringUnits (make (stringElem _) Lexical.clear a nodes),
        stringUnits (make (stringList _) Lexical.clear tailds ys)].mapM id
      return us.flatten) = _
    all_goals simp [unit,result]

private theorem delimit (single : Bool) (h : Match c
    (between (delimiter single) [delimiter single] (stringList single)) ds [] xs) :
    ∃ u, StringMeaning c ds u ∧ stringUnits (make .StringLiteral Lexical.clear ds xs) = some u := by
  obtain ⟨_,_,rfl,rfl,b⟩ := h.chars
  rcases b.opt with none|some
  · obtain ⟨rfl,rfl⟩ := none.raw.bare
    exact ⟨_,.quoted single .nil,rfl⟩
  obtain ⟨a,_,nodes,_,rfl,rfl,k,last⟩ := some.call
  obtain ⟨rfl,rfl⟩ := last.raw.bare
  obtain ⟨u,meaning,decoded⟩ := characters k
  refine ⟨_,.quoted single meaning,?_⟩
  change (do
    let units ← [Option.some ([] : Units),
      stringUnits (make (stringList single) Lexical.clear a nodes),Option.some []].mapM id
    return units.flatten) = _
  simp [decoded]

/-- SV before application of the String type's length bound. The proof
does not assume a bound on source text or on the number of UTF-16 code
units generated by its characters. -/
theorem string (h : Hit c .StringLiteral ds [] xs) :
    ∃ u, StringMeaning c ds u ∧ stringUnits (make .StringLiteral Lexical.clear ds xs) = some u := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesStringLiteral at m
  rcases List.mem_cons.mp m with rfl|m
  · exact delimit false b
  cases List.mem_singleton.mp m
  exact delimit true b

end Ecma262.Runtime.LiteralAudit
