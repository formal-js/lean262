module

public import Ecma262.Runtime.SourceAgreement.Localization.Pieces

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

/-- Each additional symbol must consume input. -/
def Positive (c : Config) (nt : NT) := ∀ {ts xs}, Piece c nt ts xs → ts ≠ []

/-- A grammar of the form A → B | A C, after evaluation of parameters. -/
def Chain (c : Config) (name start next : NT) :=
  ∀ {ts xs}, Piece c name ts xs →
    (∃ sub, xs = [node start ts sub] ∧ Piece c start ts sub) ∨
    ∃ a b p q, ts = a ++ b ∧ xs = [node name a p,node next b q] ∧
      Piece c name a p ∧ Piece c next b q

private abbrev Segment := Stream × List Node

private def Valid (c : Config) (nt : NT) (ss : List Segment) :=
  ∀ s ∈ ss, Piece c nt s.1 s.2

private def flatten (ss : List Segment) : Stream := ss.flatMap Prod.fst

private def combine (name next : NT) (a b : Segment) : Segment :=
  (a.1 ++ b.1,[node name a.1 a.2,node next b.1 b.2])

private def rebuild (name start next : NT) (first : Segment) (ss : List Segment) :=
  ss.foldl (combine name next) (first.1,[node start first.1 first.2])

private theorem decompose (h : Chain c name start next) (pos : Positive c next)
    (p : Piece c name ts xs) : ∃ a b ss, Piece c start a b ∧ Valid c next ss ∧
      ts = a ++ flatten ss ∧ (ts,xs) = rebuild name start next (a,b) ss := by
  generalize k : ts.length = n
  induction n using Nat.strongRecOn generalizing ts xs with
  | ind n ih =>
    rcases h p with ⟨b,rfl,f⟩|⟨a,b,y,z,rfl,rfl,l,r⟩
    · exact ⟨ts,b,[],f,by simp [Valid],by simp [flatten],rfl⟩
    · have ne := List.length_pos_iff.mpr (pos r)
      rw [List.length_append] at k
      obtain ⟨u,v,ss,first,all,eq,re⟩ := ih a.length (by omega) l rfl
      refine ⟨u,v,ss ++ [(b,z)],first,?_,?_,?_⟩
      · intro s m
        rcases List.mem_append.mp m with prev|last
        · exact all s prev
        · cases List.mem_singleton.mp last;exact r
      · simp [flatten,eq]
      · unfold rebuild at *
        rw [List.foldl_append,←re]
        rfl

private theorem empty_of_flat (h : Valid c nt ss) (pos : Positive c nt)
    (empty : flatten ss = []) : ss = [] := by
  cases ss with
  | nil => rfl
  | cons a ss =>
    simp only [flatten,List.flatMap_cons,List.append_eq_nil_iff] at empty
    exact (pos (h a (.head _)) empty.1).elim

private theorem same (code : Code c nt) (pos : Positive c nt)
    (a : Valid c nt ss) (b : Valid c nt ts) (flat : flatten ss = flatten ts) : ss = ts := by
  induction ss generalizing ts with
  | nil => exact (empty_of_flat b pos flat.symm).symm
  | cons s ss ih =>
    cases ts with
    | nil => exact empty_of_flat a pos flat
    | cons t ts =>
      simp only [flatten,List.flatMap_cons] at flat
      obtain ⟨p,q⟩ := code (a s (.head _)) (b t (.head _)) flat
      cases Prod.ext p q
      exact congrArg (s :: ·) (ih (fun _ m => a _ (.tail _ m)) (fun _ m => b _ (.tail _ m))
        (List.append_cancel_left flat))

theorem Chain.unique (h : Chain c name start next) (first : Code c start)
    (pos : Positive c next) (further : Code c next) : Unique c name := by
  intro ts xs ys p q
  obtain ⟨a,b,ss,s,valid,l,eq⟩ := decompose h pos p
  obtain ⟨u,v,us,t,ok,r,k⟩ := decompose h pos q
  obtain ⟨rfl,rfl⟩ := first s t (l.symm.trans r)
  cases same further pos valid ok (List.append_cancel_left (l.symm.trans r))
  exact (Prod.mk.inj (eq.trans k.symm)).2

theorem Chain.alphabet {P : Token → Prop} (h : Chain c name start next) (pos : Positive c next)
    (p : Piece c name ts xs)
    (initial : ∀ {us ys}, Piece c start us ys → ∀ t ∈ us, P t)
    (later : ∀ {us ys}, Piece c next us ys → ∀ t ∈ us, P t) : ∀ t ∈ ts, P t := by
  obtain ⟨_,_,ss,s,valid,rfl,_⟩ := decompose h pos p
  intro t m
  rcases List.mem_append.mp m with l|r
  · exact initial s t l
  · obtain ⟨a,m,mem⟩ := List.mem_flatMap.mp r
    exact later (valid a m) t mem

theorem Chain.positive (h : Chain c name start next) (first : Positive c start)
    (pos : Positive c next) : Positive c name := by
  intro ts xs p
  rcases h p with ⟨_,_,s⟩|⟨a,_,_,_,rfl,_,_,s⟩
  · exact first s
  · exact List.append_ne_nil_of_right_ne_nil a (pos s)

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
