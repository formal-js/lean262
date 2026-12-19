module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Scan

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.EscapedName
open LexicalAudit RawName
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

variable {j : Nat}

def IsName (c : Config) (src rest : Source) : Prop :=
  lexical c .IdentifierName src rest ∨ lexical c .PrivateIdentifier src rest

def probe : Source → Option (Nat × Source)
  | [] => none
  | p::xs =>
    if p = 35 then
      match xs with
      | [] => none
      | q::ys => (start q ys).map (fun pair => (pair.1 + 1,pair.2))
    else start p xs

theorem plain (eq : start p tail = some (j,rest)) (c : Config) (g : Goal) :
    Longest c g (p::tail) ((p::tail).take j) rest ∧ ¬trivia c (p::tail) rest ∧
    IsName c (p::tail) rest := by
  obtain ⟨parts,ne,read,maximal⟩ := started c eq
  have lead := leading read
  refine ⟨⟨parts,ne,(same lead).mpr read,fun _ h => maximal _ ((same lead).mp h),?_⟩,
    noTrivia lead,.inl read⟩
  exact fun num => (ParseFailure.Closed.noLexical (eliminate lead c) (by decide) num).elim

theorem tagged (eq : start p tail = some (j,rest)) (c : Config) (g : Goal) :
    Longest c g (35::p::tail) ((35::p::tail).take (j+1)) rest ∧ ¬trivia c (35::p::tail) rest ∧
    IsName c (35::p::tail) rest := by
  obtain ⟨parts,_,read,maximal⟩ := started c eq
  have lead := leading read
  refine ⟨⟨congrArg (List.cons 35) parts,List.cons_ne_nil _ _,(samePrivate lead).mpr read,
    fun _ h => maximal _ ((samePrivate lead).mp h),?_⟩,noPrivateTrivia lead,.inr (RawName.hash.mpr read)⟩
  exact fun num => (ParseFailure.Closed.noLexical (TriviaAudit.hashClosed c) (by decide) num).elim

theorem found (eq : probe src = some (j,rest)) (c : Config) (g : Goal) :
    Longest c g src (src.take j) rest ∧ ¬trivia c src rest ∧ IsName c src rest := by
  cases src with
  | nil => contradiction
  | cons x xs =>
    simp only [probe.eq_def] at eq
    split at eq
    · rename_i yes
      subst x
      cases xs with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨⟨n,r⟩,ok,pair⟩ := Option.map_eq_some_iff.mp eq
        cases pair
        exact tagged ok c g
    · exact plain eq c g

theorem complete (h : IsName c src rest) : ∃ pair, probe src = some pair := by
  rcases h with name|priv
  · cases src with
    | nil => exact (nonempty name).elim
    | cons x xs =>
      have no : x ≠ 35 := by
        rintro rfl
        exact ParseFailure.Closed.noLexical (TriviaAudit.hashClosed c) (by decide) name
      simp only [probe.eq_def]
      rw [ite_eq_right no]
      exact present name
  · obtain ⟨tail,rfl,name⟩ := nonemptyPrivate priv
    cases tail with
    | nil => exact (nonempty name).elim
    | cons y ys =>
      obtain ⟨pair,h⟩ := present name
      simp [probe,h]

end Ecma262.Grammar.TokenAudit.EscapedName
