module

public import Ecma262.Runtime.SourceAgreement.Localization.Comma

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Comma
open Grammar Layouts

def free (back : Bool) (nt : NT) :=
  !(info nt).empty && !(if back then (info nt).last else (info nt).first)

def edge (back : Bool) : List Atom → List Bool
  | .word w :: xs => (w == [44]) :: edge back xs
  | .call nt _ :: _ => if free back nt then [false] else []
  | _ => []

def trace (words : List (List Nat)) := words.map (· == [44])

theorem Covered.edge (h : Covered (info nt) ts) (ok : free back nt = true) :
    [false] <+: trace (orient back (text ts)) := by
  simp only [free,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have ne : ts ≠ [] := fun eq => Bool.noConfusion (ok.1.symm.trans (h.empty eq))
  cases back with
  | false =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      have absent : mark t = false := Bool.eq_false_iff.mpr fun yes =>
        Bool.noConfusion (ok.2.symm.trans (h.first _ _ rfl yes))
      exact List.cons_prefix_cons.mpr ⟨absent.symm,List.nil_prefix⟩
  | true =>
    have eq := List.reverse_reverse ts
    cases r : ts.reverse with
    | nil =>
      simp at r; contradiction
    | cons t pre =>
      rw [r,List.reverse_cons] at eq
      have absent : mark t = false := Bool.eq_false_iff.mpr fun yes =>
        Bool.noConfusion (ok.2.symm.trans (h.last _ _ eq.symm yes))
      change [false] <+: trace (List.map _ ts).reverse
      rw [←List.map_reverse,r]
      exact List.cons_prefix_cons.mpr ⟨absent.symm,List.nil_prefix⟩

theorem matchesEdge (h : Fits c env slots xs) (back : Bool) :
    edge back slots <+: trace (flatten back xs) := by
  induction h with
  | done | token => exact List.nil_prefix
  | word t _ ih =>
    have one : orient back (text [t]) = [t.text.map Fin.val] := by cases back <;> rfl
    rw [flatten,List.flatMap_cons,Node.span,one]
    exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩
  | call syn lic _ _ =>
    rw [edge]
    split
    · rename_i ok
      rw [flatten,List.flatMap_cons,Node.span,trace,List.map_append]
      exact ((covered syn lic).edge ok).trans (List.prefix_append _ _)
    · exact List.nil_prefix

def compareEdge (back : Bool) (x y : List Atom) :=
  let a := edge back (orient back x)
  let b := edge back (orient back y)
  a.isPrefixOf b || b.isPrefixOf a

theorem edge_agree (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) (back : Bool) :
    compareEdge back x y = true := by
  have p := matchesEdge (a.oriented back) back
  have q := matchesEdge (b.oriented back) back
  rw [flatten_orient,eq] at p
  rw [flatten_orient] at q
  exact Bool.or_eq_true_iff.mpr ((List.prefix_or_prefix_of_prefix p q).imp
    List.isPrefixOf_iff_prefix.mpr List.isPrefixOf_iff_prefix.mpr)

def crosses (c : Config) (n m : Nat) (x y : List Atom) :=
  Categories.crosses c n m x y && compareEdge true x y && compareEdge false x y

def choice (c : Config) (n m : Nat) : List (List Atom) → Bool
  | [] => false
  | x :: xs => xs.any (crosses c n m x) || choice c n m xs

def sites (c : Config) (n m : Nat) :=
  (Categories.sites c n m).filter fun nt =>
    !((rows c nt).all (anchored c)) || choice c n m (rows c nt)



private theorem cross (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) (n m : Nat) :
    crosses c n m x y = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨conflict_of n a b eq,Categories.compatible a ax b by' eq m⟩,edge_agree a b eq true⟩,
    edge_agree a b eq false⟩

theorem choose (h : choice c n m all = false) (l : x ∈ all) (r : y ∈ all)
    (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y := by
  induction all with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨none,k⟩ := Bool.or_eq_false_iff.mp h
    have bad := List.any_eq_false.mp none
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (bad _ v (cross a ax b by' eq n m)).elim
    · exact (bad _ u (cross b by' a ax eq.symm n m)).elim
    · exact ih k u v

end Ecma262.Runtime.SourceAgreement.Localization.Comma
