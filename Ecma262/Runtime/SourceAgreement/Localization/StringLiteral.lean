module

public import Ecma262.Runtime.SourceAgreement.Localization.Delimited

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals

def followsLine (ds : List Nat) : Bool :=
  match ds with
  | 92 :: d :: _ => line d
  | _ => false

def continuedTree (ds : List Nat) : List Nat × List Node :=
  let line := lineTree ds.tail
  let children := [literal [92],make .LineTerminatorSequence clear line.1 line.2]
  (92 :: line.1,[make .LineContinuation clear (92 :: line.1) children])

theorem continuation (h : Match c [.call .LineContinuation []] ds rest xs) :
    (∃ tail, ds = 92 :: tail) ∧ followsLine (ds ++ rest) = true ∧
      continuedTree (ds ++ rest) = (ds,xs) := by
  obtain ⟨_,rfl,last⟩ := h.only
  obtain ⟨d,tail,sub,rfl,rfl,l,k⟩ := continued last
  exact ⟨⟨_,rfl⟩,l,by simp only [continuedTree,List.cons_append,List.tail_cons] at *;rw [k]⟩

def stringElem (single : Bool) : NT := if single then .SingleStringCharacter else .DoubleStringCharacter
def stringList (single : Bool) : NT := if single then .SingleStringCharacters else .DoubleStringCharacters

private def ordinaryTree (d : Nat) :=
  if d = 8232 ∨ d = 8233 then [literal [d]] else [unit .SourceCharacter d]

private def Form (c : Config) (ds rest : List Nat) (xs : List Node) :=
  (∃ d, ds = [d] ∧ d ≠ 92 ∧ xs = ordinaryTree d) ∨
  (∃ tail, ds = 92 :: tail ∧
    if followsLine (ds ++ rest) then continuedTree (ds ++ rest) = (ds,xs)
    else ∃ sub, xs = [literal [92],make .EscapeSequence clear tail sub] ∧
      Hit c .EscapeSequence tail rest sub)

private theorem plain {q : Nat}
    (h : Match c [.call .SourceCharacter []] ds rest xs)
    (check : (Condition.exclude ([[q]] ++ [[92]] ++ [[10],[13],[8232],[8233]])).holds c ds) :
    Form c ds rest xs := by
  obtain ⟨_,rfl,last⟩ := h.only
  obtain ⟨d,rfl,rfl⟩ := last.source
  have ne : d ≠ 92 ∧ d ≠ 8232 ∧ d ≠ 8233 := by
    simp [Condition.holds] at check
    omega
  exact .inl ⟨_,rfl,ne.1,by simp [ordinaryTree,unit,ne.2.1,ne.2.2]⟩

private theorem separator (h : Match c [.chars [d]] ds rest xs) (ok : d = 8232 ∨ d = 8233) :
    Form c ds rest xs := by
  obtain ⟨rfl,rfl⟩ := h.raw.bare
  exact .inl ⟨_,rfl,by omega,by simp [ordinaryTree,ok]⟩

private theorem escaped (h : Match c [.chars [92],.call .EscapeSequence []] ds rest xs) :
    Form c ds rest xs := by
  obtain ⟨_,_,rfl,rfl,t⟩ := h.chars
  obtain ⟨sub,rfl,last⟩ := t.only
  obtain ⟨_,_,rfl,l⟩ := escapeFirst false last
  rw [List.singleton_append]
  refine .inr ⟨_,rfl,?_⟩
  simp only [List.cons_append,followsLine,l,Bool.false_eq_true,ite_false]
  exact ⟨_,rfl,last⟩

private theorem lineCont (h : Match c [.call .LineContinuation []] ds rest xs) :
    Form c ds rest xs := by
  obtain ⟨⟨_,rfl⟩,l,k⟩ := continuation h
  exact .inr ⟨_,rfl,by rw [ite_eq_left l];exact k⟩

private theorem form (single : Bool) (h : Hit c (stringElem single) ds rest xs) :
    Form c ds rest xs := by
  obtain ⟨r,m,check,b⟩ := h.row
  have rows : productions c (stringElem single) = [
      ⟨[], [.call .SourceCharacter []],.exclude
        ([[(if single then 39 else 34)]] ++ [[92]] ++ [[10],[13],[8232],[8233]])⟩,
      ⟨[], [.chars [8232]],.always⟩,⟨[], [.chars [8233]],.always⟩,
      ⟨[], [.chars [92],.call .EscapeSequence []],.always⟩,
      ⟨[], [.call .LineContinuation []],.always⟩] := by cases single <;> rfl
  rw [rows] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact plain (q := if single then 39 else 34) b check
  · exact separator b (.inl rfl)
  · exact separator b (.inr rfl)
  · exact escaped b
  · exact lineCont b

theorem stringPredict (c : Config) (single : Bool) : Predict c (stringElem single) := by
  intro ds es r s xs ys p q eq
  rcases form single p with ⟨a,rfl,l,rfl⟩|⟨a,rfl,l⟩ <;>
    rcases form single q with ⟨b,rfl,k,rfl⟩|⟨b,rfl,k⟩
  · cases (List.cons.inj eq).1;exact ⟨rfl,rfl⟩
  · exact (l (List.cons.inj eq).1).elim
  · exact (k (List.cons.inj eq.symm).1).elim
  · rw [eq] at l
    split at l <;> rename_i branch
    · rw [ite_eq_left branch] at k
      exact Prod.mk.inj (l.symm.trans k)
    · rw [ite_eq_right branch] at k
      obtain ⟨_,rfl,x⟩ := l
      obtain ⟨_,rfl,y⟩ := k
      obtain ⟨rfl,rfl⟩ := escapePredict c false x y (List.cons.inj eq).2
      exact ⟨rfl,rfl⟩

theorem stringPositive (c : Config) (single : Bool) : Positive c (stringElem single) := by
  intro _ _ _ h
  rcases form single h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> exact List.cons_ne_nil _ _

theorem stringLiteral (c : Config) : Fixed c .StringLiteral := by
  intro ds rest xs ys p q
  obtain ⟨r,m,_,b⟩ := p.row
  obtain ⟨s,n,_,d⟩ := q.row
  change r ∈ rulesStringLiteral at m
  change s ∈ rulesStringLiteral at n
  simp only [rulesStringLiteral,List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl
  · exact delimited (name := .DoubleStringCharacters) (before := 34) (after := [34])
      (elem := .DoubleStringCharacter) rfl (stringPositive c false) (stringPredict c false) b d
  · obtain ⟨_,_,rfl,_⟩ := b.chars
    obtain ⟨_,_,eq,_⟩ := d.chars
    cases eq
  · obtain ⟨_,_,rfl,_⟩ := b.chars
    obtain ⟨_,_,eq,_⟩ := d.chars
    cases eq
  · exact delimited (name := .SingleStringCharacters) (before := 39) (after := [39])
      (elem := .SingleStringCharacter) rfl (stringPositive c true) (stringPredict c true) b d

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
