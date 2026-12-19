module

public import Ecma262.Runtime.SourceAgreement.Localization.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

/-- Left-recursive repetition A → ε | A B. -/
def Repetition (c : Config) (name elem : NT) :=
  ∀ {ts xs}, Piece c name ts xs →
    (ts = [] ∧ xs = []) ∨
    ∃ a b p q, ts = a ++ b ∧ xs = [node name a p,node elem b q] ∧
      Piece c name a p ∧ Piece c elem b q

theorem Repetition.rows
    (eq : productions c name =
      [⟨[],[],.always⟩,⟨[],[.call name [],.call elem []],.always⟩]) : Repetition c name elem := by
  intro ts xs h
  obtain ⟨r,m,_,d⟩ := h.row
  rw [eq] at m
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl d.empty
  cases List.mem_singleton.mp m
  obtain ⟨_,_,_,_,rfl,rfl,first,q⟩ := d.call
  obtain ⟨_,rfl,second⟩ := q.only
  exact .inr ⟨_,_,_,_,rfl,rfl,first,second⟩

/-- No further complete element can start in the following suffix. -/
def Stops (c : Config) (elem : NT) (suffix : Stream) :=
  ∀ {ts xs rest}, Piece c elem ts xs → suffix ≠ ts ++ rest

theorem Positive.stop (h : Positive c nt) : Stops c nt [] := by
  intro ts xs rest p eq
  exact h p (List.append_eq_nil_iff.mp eq.symm).1

namespace Repetition

private abbrev UnitPart := Stream × List Node

private def ok (c : Config) (nt : NT) (ss : List UnitPart) :=
  ∀ s ∈ ss, Piece c nt s.1 s.2

private def join (ss : List UnitPart) : Stream := ss.flatMap Prod.fst

private def combine (name next : NT) (a b : UnitPart) : UnitPart :=
  (a.1 ++ b.1,[node name a.1 a.2,node next b.1 b.2])

private def rebuild (name next : NT) (ss : List UnitPart) :=
  ss.foldl (combine name next) ([],[])

private theorem decompose (h : Repetition c name elem) (pos : Positive c elem)
    (p : Piece c name ts xs) : ∃ ss, ok c elem ss ∧ ts = join ss ∧
      (ts,xs) = rebuild name elem ss := by
  generalize k : ts.length = n
  induction n using Nat.strongRecOn generalizing ts xs with
  | ind n ih =>
    rcases h p with ⟨rfl,rfl⟩|⟨a,b,y,z,rfl,rfl,l,r⟩
    · exact ⟨[],by simp [ok],rfl,rfl⟩
    · have ne := List.length_pos_iff.mpr (pos r)
      rw [List.length_append] at k
      obtain ⟨ss,all,eq,re⟩ := ih a.length (by omega) l rfl
      refine ⟨ss ++ [(b,z)],?_,?_,?_⟩
      · intro s m
        rcases List.mem_append.mp m with prev|last
        · exact all s prev
        · cases List.mem_singleton.mp last;exact r
      · simp [join,eq]
      · unfold rebuild at *
        rw [List.foldl_append,←re]
        rfl

private theorem ends (code : Code c nt)
    (a : ok c nt ss) (b : ok c nt ts) (l : Stops c nt s) (r : Stops c nt t)
    (flat : join ss ++ s = join ts ++ t) : ss = ts := by
  induction ss generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons x xs =>
      simp only [join,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_assoc] at flat
      exact (l (b x (.head _)) flat).elim
  | cons x xs ih =>
    cases ts with
    | nil =>
      simp only [join,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_assoc] at flat
      exact (r (a x (.head _)) flat.symm).elim
    | cons y ys =>
      simp only [join,List.flatMap_cons,List.append_assoc] at flat
      obtain ⟨p,q⟩ := code (a x (.head _)) (b y (.head _)) flat
      cases Prod.ext p q
      exact congrArg (x :: ·) (ih (fun _ m => a _ (.tail _ m)) (fun _ m => b _ (.tail _ m))
        (List.append_cancel_left flat))

theorem terminated (h : Repetition c name elem) (pos : Positive c elem) (code : Code c elem)
    (p : Piece c name a xs) (q : Piece c name b ys) (l : Stops c elem s) (r : Stops c elem t)
    (flat : a ++ s = b ++ t) : a = b ∧ xs = ys := by
  obtain ⟨ss,valid,rfl,eq⟩ := decompose h pos p
  obtain ⟨us,ok,rfl,k⟩ := decompose h pos q
  cases ends code valid ok l r flat
  exact ⟨rfl,(Prod.mk.inj (eq.trans k.symm)).2⟩

theorem unique (h : Repetition c name elem) (pos : Positive c elem)
    (code : Code c elem) : Unique c name :=
  fun p q => (terminated h pos code p q (Positive.stop pos) (Positive.stop pos) rfl).2

end Repetition
end Ecma262.Runtime.SourceAgreement.Localization.Lexical
