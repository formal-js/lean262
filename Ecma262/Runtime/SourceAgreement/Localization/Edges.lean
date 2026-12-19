module

public import Ecma262.Runtime.SourceAgreement.Localization.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Layouts
open Grammar LexicalAudit

/-- A fixed sequence of terminal words at either end can extend into
the next child. Only these projections of the rule determine the
necessary condition here. -/
def orient {α} (back : Bool) (xs : List α) := if back then xs.reverse else xs

private def expandEdge (child : NT → List (List (List Nat))) : List Atom → List (List (List Nat))
  | [] => [[]]
  | .word t :: tail => (expandEdge child tail).map (t :: ·)
  | .call nt _ :: _ => child nt
  | _ => [[]]

def edge (c : Config) (back : Bool) : Nat → List Atom → List (List (List Nat))
  | 0 => expandEdge (fun _ => [[]])
  | n + 1 => expandEdge fun nt =>
    (rows c nt).flatMap fun child => edge c back n (orient back child)

private theorem wordEdge (c : Config) (back : Bool) (n : Nat) (t : List Nat) (tail : List Atom) :
    edge c back n (.word t :: tail) = (edge c back n tail).map (t :: ·) := by
  cases n <;> rfl

def flatten (back : Bool) (xs : List Node) :=
  xs.flatMap fun x => orient back (text x.span)

theorem flatten_front (xs : List Node) :
    flatten false xs = text (xs.flatMap Node.span) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [flatten,List.flatMap_cons,List.flatMap_cons]
    unfold flatten text at *
    simp [orient] at ih ⊢
    exact ih

theorem flatten_back (xs : List Node) :
    flatten true xs.reverse = (text (xs.flatMap Node.span)).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons]
    unfold flatten text at *
    simp [orient] at ih ⊢
    exact ih

theorem flatten_orient (back : Bool) (xs : List Node) :
    flatten back (orient back xs) = orient back (text (xs.flatMap Node.span)) := by
  cases back
  · exact flatten_front xs
  · exact flatten_back xs

theorem Fits.oriented (h : Fits c env slots xs) (back : Bool) :
    Fits c env (orient back slots) (orient back xs) := by
  cases back
  · exact h
  · exact h.reverse

private theorem getEdge (back : Bool) (h : Fits c env slots xs) (fuel : Nat) :
    ∃ words ∈ edge c back fuel slots, words <+: flatten back xs := by
  induction fuel generalizing env slots xs with
  | zero =>
    induction h with
    | done => exact ⟨[],.head _,List.nil_prefix⟩
    | call | token => exact ⟨[],.head _,List.nil_prefix⟩
    | word t _ ih =>
      obtain ⟨_,m,p⟩ := ih
      refine ⟨_,by rw [wordEdge]; exact List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
      have one : orient back (text [t]) = [t.text.map Fin.val] := by cases back <;> rfl
      rw [flatten,List.flatMap_cons,Node.span,one]
      exact List.cons_prefix_cons.mpr ⟨rfl,p⟩
  | succ n previous =>
    induction h with
    | done => exact ⟨[],.head _,List.nil_prefix⟩
    | token => exact ⟨[],.head _,List.nil_prefix⟩
    | word t _ ih =>
      obtain ⟨_,m,p⟩ := ih
      refine ⟨_,by rw [wordEdge]; exact List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
      have one : orient back (text [t]) = [t.text.map Fin.val] := by cases back <;> rfl
      rw [flatten,List.flatMap_cons,Node.span,one]
      exact List.cons_prefix_cons.mpr ⟨rfl,p⟩
    | call syn lic _ _ =>
      obtain ⟨child,m,k⟩ := layout syn lic
      obtain ⟨words,inside,p⟩ := previous (k.oriented back)
      rw [flatten_orient,lic.span] at p
      refine ⟨words,by rw [edge,expandEdge];exact List.mem_flatMap.mpr ⟨child,m,inside⟩,?_⟩
      rw [flatten,List.flatMap_cons,Node.span]
      exact p.trans (List.prefix_append _ _)

def overlaps (a b : List (List Nat)) :=
  a.isPrefixOf b || b.isPrefixOf a

def compareEdge (c : Config) (n : Nat) (back : Bool) (x y : List Atom) :=
  (edge c back n (orient back x)).any fun a =>
    (edge c back n (orient back y)).any (overlaps a)

theorem edge_agree (n : Nat) (back : Bool) (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) :
    compareEdge c n back x y = true := by
  obtain ⟨_,ma,p⟩ := getEdge back (a.oriented back) n
  obtain ⟨_,mb,q⟩ := getEdge back (b.oriented back) n
  rw [flatten_orient,eq] at p
  rw [flatten_orient] at q
  exact List.any_eq_true.mpr ⟨_,ma,List.any_eq_true.mpr ⟨_,mb,
    Bool.or_eq_true_iff.mpr ((List.prefix_or_prefix_of_prefix p q).imp
      List.isPrefixOf_iff_prefix.mpr List.isPrefixOf_iff_prefix.mpr)⟩⟩

def conflict (c : Config) (n : Nat) (x y : List Atom) :=
  compatible c x y && compareEdge c n false x y && compareEdge c n true x y

theorem conflict_of (n : Nat) (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : conflict c n x y = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a.compatible b eq,
    edge_agree n false a b eq⟩,edge_agree n true a b eq⟩

def branches (c : Config) (n : Nat) : List (List Atom) → Bool
  | [] => false
  | x :: xs => xs.any (conflict c n x) || branches c n xs

theorem unique_branch (h : branches c n all = false) (l : x ∈ all) (r : y ∈ all)
    (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y := by
  induction all with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨none,tail⟩ := Bool.or_eq_false_iff.mp h
    have bad := List.any_eq_false.mp none
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (bad _ v (conflict_of n a b eq)).elim
    · exact (bad _ u (conflict_of n b a eq.symm)).elim
    · exact ih tail u v

def suspects (c : Config) (n : Nat) :=
  (candidates c).filter fun nt => canSplit c nt || branches c n (rows c nt)
theorem violates_choice (syn : syntactic nt = true) (n : Nat)
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys)
    (ne : xs.map tag ≠ ys.map tag) : branches c n (rows c nt) = true := by
  obtain ⟨_,l,a⟩ := layout syn p
  obtain ⟨_,r,b⟩ := layout syn q
  cases h : branches c n (rows c nt)
  · have same := unique_branch h l r a b (p.span.trans q.span.symm)
    exact (ne (by rw [a.tags,b.tags,same])).elim
  · rfl

/-- Both ends of every expanded production are tested. A depth bound
affects only how far the exclusion proof can see. No depth bound is
placed on any of the parses in a witness. -/
def Divergent (c : Config) (n : Nat) (w : Stream) :=
  ∃ nt ∈ suspects c n, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ((branches c n (rows c nt) = true ∧ xs.map tag ≠ ys.map tag) ∨
      (canSplit c nt = true ∧ xs.map tag = ys.map tag ∧ xs.map width ≠ ys.map width))

theorem narrow (h : SyntaxFork c w) (n : Nat) : Divergent c n w := by
  obtain ⟨nt,mem,_,_,_,_,_,region,p,q,l|r⟩ := local_fork h
  · have syn := syntactic_member (List.mem_filter.mp mem).1
    have branch := violates_choice syn n p q l.2
    exact ⟨nt,List.mem_filter.mpr ⟨mem,Bool.or_eq_true_iff.mpr (.inr branch)⟩,_,_,_,_,_,
      region,p,q,.inl ⟨branch,l.2⟩⟩
  · exact ⟨nt,List.mem_filter.mpr ⟨mem,Bool.or_eq_true_iff.mpr (.inl r.1)⟩,_,_,_,_,_,
      region,p,q,.inr r⟩

end Ecma262.Runtime.SourceAgreement.Localization.Layouts
