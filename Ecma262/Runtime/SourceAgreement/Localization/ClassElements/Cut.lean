module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ClassElements
open Grammar Nesting Enclosure

def label (t : Token) := t.text.map Fin.val

/-- A class element's first unbracketed semicolon, equals or left
brace distinguishes a field or empty element from a body. -/
def Mark (t : Token) := label t = [59] ∨ label t = [61] ∨ label t = [123]

structure Header (ts : Stream) : Prop where
  balance : depth ts = 0
  noMark : ∀ a t b, ts = a ++ t :: b → depth a = 0 → ¬Mark t

theorem Header.empty : Header [] :=
  ⟨rfl,by rintro (_|⟨_,_⟩) _ _ eq <;> contradiction⟩

theorem Header.join (p : Header xs) (q : Header ys) : Header (xs ++ ys) := by
  refine ⟨by rw [add,p.balance,q.balance];rfl,?_⟩
  intro a t b eq zero
  rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,h⟩|⟨more,rfl,h⟩
  · rw [add,p.balance,Int.zero_add] at zero
    exact q.noMark _ _ _ h zero
  · cases more with
    | nil =>
      have z : depth [] = 0 := rfl
      exact q.noMark [] t _ h.symm z
    | cons u suffix =>
      cases h
      exact p.noMark _ _ _ rfl zero

theorem Header.group (p : Whole xs) (zero : depth xs = 0)
    (start : ∀ t tail, xs = t :: tail → ¬Mark t) : Header xs := by
  refine ⟨zero,?_⟩
  intro a t b eq d
  by_cases e : a = []
  · subst a; exact start _ _ eq
  · exact (List.cons_ne_nil _ _ (p.proper _ _ eq e d)).elim

theorem Header.keyword (t : Token) (value : stamp t = (0,14)) : Header [t] := by
  refine ⟨by rw [cons,value];rfl,?_⟩
  rintro (_|⟨_,_⟩) x rest eq _ bad
  · cases eq
    change physical (label _) = _ at value
    rcases bad with h|h|h <;> rw [h] at value <;> contradiction
  · simp at eq

inductive Ending (t : Token) (tail : Stream) : Prop
  | field (kind : label t = [59] ∨ label t = [61])
      (eq : t :: tail = pre ++ [semi]) (before : depth pre = 0)
      (safe : Hidden 0 pre) (sep : label semi = [59])
  | block (kind : label t = [123]) (whole : Whole (t :: tail))
      (zero : depth (t :: tail) = 0)

theorem Ending.mark (p : Ending t tail) : Mark t := by
  cases p with
  | field kind => rcases kind with h|h; exact .inl h; exact .inr (.inl h)
  | block kind => exact .inr (.inr kind)

private theorem firstSemi (safe : Hidden 0 pre) (before : depth pre = 0)
    (sep : label semi = [59]) (rest : Stream) :
    Marker false 0 pre semi rest := by
  have eq : stamp semi = (0,0) := by rw [stamp,show semi.text.map Fin.val = [59] from sep];rfl
  exact ⟨before,congrArg Prod.fst eq,congrArg Prod.snd eq,safe⟩

theorem Ending.unique (p : Ending t xs) (q : Ending t ys) (eq : xs ++ rest = ys ++ suffix) :
    xs = ys := by
  have full : (t :: xs) ++ rest = (t :: ys) ++ suffix := congrArg (t :: ·) eq
  cases p with
  | field kind a d safe sep =>
    cases q with
    | field _ b g hid semi =>
      rw [a,b,List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append] at full
      obtain ⟨rfl,rfl,_⟩ := (firstSemi safe d sep _).same (firstSemi hid g semi _) full
      exact (List.cons.inj (a.trans b.symm)).2
    | block k =>
      rw [k] at kind
      simp at kind
  | block k whole zero =>
    cases q with
    | field kind =>
      rw [k] at kind
      simp at kind
    | block _ other level => exact (List.cons.inj (whole.unique other zero level full)).2

def Cut (ts : Stream) :=
  ∃ pre t tail, ts = pre ++ t :: tail ∧ Header pre ∧ Ending t tail

theorem Cut.prepend (h : Header xs) (p : Cut ys) : Cut (xs ++ ys) := by
  obtain ⟨_,_,_,rfl,a,b⟩ := p
  exact ⟨_,_,_,(List.append_assoc ..).symm,h.join a,b⟩

theorem Cut.unique (p : Cut xs) (q : Cut ys) (eq : xs ++ rest = ys ++ suffix) :
    xs = ys := by
  obtain ⟨a,t,b,rfl,h,v⟩ := p
  obtain ⟨x,u,y,rfl,k,w⟩ := q
  rw [List.append_assoc,List.append_assoc,List.cons_append,List.cons_append] at eq
  have same : a = x := by
    rcases List.append_eq_append_iff.mp eq with ⟨more,l,r⟩|⟨more,l,r⟩
    · cases more with
      | nil => simpa using l.symm
      | cons z zs =>
        obtain ⟨rfl,_⟩ := List.cons.inj r
        exact (k.noMark a _ _ l h.balance v.mark).elim
    · cases more with
      | nil => simpa using l
      | cons z zs =>
        obtain ⟨rfl,_⟩ := List.cons.inj r
        exact (h.noMark x _ _ l k.balance w.mark).elim
  subst x
  obtain ⟨rfl,e⟩ := List.cons.inj (List.append_cancel_left eq)
  rw [v.unique w e]

end Ecma262.Runtime.SourceAgreement.Localization.ClassElements
