module

public import Ecma262.Runtime.SourceAgreement.Localization.Escapes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals

def Positive (c : Config) (nt : NT) := ∀ {ds s xs}, Hit c nt ds s xs → ds ≠ []

def Repeats (c : Config) (name elem : NT) :=
  productions c name = [⟨[],[.call elem [],.opt (.call name [])],.always⟩]

private theorem head (rules : Repeats c name elem) (h : Hit c name ds s xs) :
    ∃ a b sub tail, ds = a ++ b ∧ xs = make elem clear a sub :: tail ∧
      Hit c elem a (b ++ s) sub ∧ Match c [.opt (.call name [])] b s tail := by
  obtain ⟨r,m,_,d⟩ := h.row
  rw [rules,List.mem_singleton] at m
  subst r
  exact d.call

private theorem opt (rules : Repeats c name elem) (pos : Positive c elem)
    (h : Match c [.opt (.call name [])] ds s xs) :
    (ds = [] ∧ xs = []) ∨
    (ds ≠ [] ∧ ∃ sub, xs = [make name clear ds sub] ∧ Hit c name ds s sub) := by
  rcases h.opt with a|b
  · exact .inl a.raw.done
  obtain ⟨_,rfl,k⟩ := b.only
  obtain ⟨_,_,_,_,rfl,_,first,_⟩ := head rules k
  exact .inr ⟨List.append_ne_nil_of_left_ne_nil (pos first) _,_,rfl,k⟩

/-- Right-recursive character lists are unambiguous whenever the first
character has positive width and is determined by the remaining input.
This includes the last character before a terminating delimiter. -/
theorem optionalUnique (rules : Repeats c name elem) (pos : Positive c elem)
    (code : Predict c elem) (p : Match c [.opt (.call name [])] ds rest xs)
    (q : Match c [.opt (.call name [])] ds rest ys) : xs = ys := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs ys with
  | ind n ih =>
    rcases opt rules pos p with ⟨empty,rfl⟩|⟨ne,_,rfl,x⟩ <;>
      rcases opt rules pos q with ⟨empty',rfl⟩|⟨ne',_,rfl,y⟩
    · rfl
    · contradiction
    · contradiction
    · obtain ⟨a,b,_,_,rfl,rfl,left,u⟩ := head rules x
      obtain ⟨d,e,_,_,split,rfl,right,v⟩ := head rules y
      have shared : a ++ (b ++ rest) = d ++ (e ++ rest) := by
        rw [←List.append_assoc,split,List.append_assoc]
      obtain ⟨rfl,rfl⟩ := code left right shared
      cases List.append_cancel_left split
      have positive := List.length_pos_iff.mpr (pos left)
      rw [List.length_append] at eq
      rw [ih b.length (by omega) u v rfl]

def between (before : Nat) (after : List Nat) (name : NT) :=
  [Atom.chars [before],.opt (.call name []),.chars after]

private theorem view (h : Match c (between before after name) ds rest xs) :
    ∃ a sub, ds = before :: (a ++ after) ∧ xs = literal [before] :: (sub ++ [literal after]) ∧
      Match c [.opt (.call name [])] a (after ++ rest) sub := by
  obtain ⟨_,_,rfl,rfl,b⟩ := h.chars
  rcases b.opt with absent|present
  · obtain ⟨rfl,rfl⟩ := absent.raw.bare
    obtain ⟨ps,s,ok,rfl,_⟩ := absent
    exact ⟨[],[],rfl,rfl,[],ps ++ s,rfl,by rw [List.map_append,ok],.skip .done,rfl⟩
  · obtain ⟨a,_,sub,_,rfl,rfl,k,t⟩ := present.call
    obtain ⟨rfl,rfl⟩ := t.raw.bare
    refine ⟨a,[make name clear a sub],rfl,rfl,?_⟩
    obtain ⟨l,r,rfl,eq,row,mem,cond,check,d,rfl⟩ := k
    exact ⟨l,r,rfl,eq,.take (.call mem cond d check .done),
      by simp only [Derivation.forest,make,Numerals.spelling];rfl⟩

theorem delimited (rules : Repeats c name elem) (pos : Positive c elem)
    (code : Predict c elem)
    (p : Match c (between before after name) ds rest xs)
    (q : Match c (between before after name) ds rest ys) : xs = ys := by
  obtain ⟨_,_,rfl,rfl,l⟩ := view p
  obtain ⟨_,_,eq,rfl,r⟩ := view q
  cases List.append_cancel_right (List.cons.inj eq).2
  rw [optionalUnique rules pos code l r]

theorem oneDelimiter (row : productions c nt = [⟨[],between before after name,.always⟩])
    (rules : Repeats c name elem) (pos : Positive c elem) (code : Predict c elem) :
    Fixed c nt := by
  intro ds rest xs ys p q
  obtain ⟨r,m,_,d⟩ := p.row
  obtain ⟨s,n,_,e⟩ := q.row
  rw [row,List.mem_singleton] at m n
  subst r s
  exact delimited rules pos code d e

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
