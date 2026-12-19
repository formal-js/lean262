module

public import Ecma262.Runtime.SourceAgreement.Localization.Categories

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Categories
open Grammar Layouts Nesting

def kinds (ts : Stream) := ts.map fun t => kind (t.text.map Fin.val)

private def collect (child : NT → List (List Kind)) : List Atom → List (List Kind)
  | [] => [[]]
  | .word w :: xs => (collect child xs).map (kind w :: ·)
  | .token nt _ :: xs =>
    (possibilities nt).flatMap fun k => (collect child xs).map (k :: ·)
  | .call nt _ :: xs =>
    if nt = .Identifier then (collect child xs).map (.ordinary :: ·) else child nt
  | _ => [[]]

def frontier (c : Config) : Nat → List Atom → List (List Kind)
  | 0 => collect (fun _ => [[]])
  | n+1 => collect fun nt => (rows c nt).flatMap (frontier c n)

private theorem project {child : NT → List (List Kind)} (p : Fits c env slots xs) (h : Supplied c xs rest)
    (branch : ∀ {env ts rest xs nt}, LexicalAudit.syntactic nt = true →
      Licensed c nt env ts rest xs → ∃ ks ∈ child nt, ks <+: kinds ts) :
    ∃ ks ∈ collect child slots, ks <+: kinds (xs.flatMap Node.span) := by
  induction p with
  | done => exact ⟨[],.head _,List.nil_prefix⟩
  | word t _ ih =>
    obtain ⟨_,m,k⟩ := ih h.tail
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,List.cons_prefix_cons.mpr ⟨rfl,k⟩⟩
  | token _ ih =>
    obtain ⟨_,m,k⟩ := ih h.tail
    cases h.head with
    | token cat parsed =>
      exact ⟨_,List.mem_flatMap.mpr ⟨_,member cat parsed,List.mem_map.mpr ⟨_,m,rfl⟩⟩,
        List.cons_prefix_cons.mpr ⟨rfl,k⟩⟩
  | @call nt _ ts _ _ _ _ syn lic _ ih =>
    rw [collect,List.flatMap_cons,Node.span]
    split
    · subst nt
      obtain ⟨t,rfl,ident⟩ := identifier lic
      obtain ⟨_,m,k⟩ := ih h.tail
      exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,List.cons_prefix_cons.mpr ⟨ident.symm,k⟩⟩
    · obtain ⟨_,m,k⟩ := branch syn lic
      rw [kinds,List.map_append]
      exact ⟨_,m,k.trans (List.prefix_append _ _)⟩

theorem path (p : Fits c env slots xs) (h : Supplied c xs rest) (n : Nat) :
    ∃ ks ∈ frontier c n slots, ks <+: kinds (xs.flatMap Node.span) := by
  induction n generalizing env slots xs rest with
  | zero => exact project p h (child := fun _ => [[]]) (fun _ _ => ⟨[],.head _,List.nil_prefix⟩)
  | succ n ih =>
    rw [frontier]
    apply project p h
    intro env ts rest xs nt syn lic
    obtain ⟨_,m,k⟩ := layout syn lic
    obtain ⟨_,u,v⟩ := ih k (lic.children syn)
    rw [lic.span] at v
    exact ⟨_,List.mem_flatMap.mpr ⟨_,m,u⟩,v⟩

def shared (a b : List Kind) := a.isPrefixOf b || b.isPrefixOf a
def compatibleStart (c : Config) (n : Nat) (x y : List Atom) :=
  (frontier c n x).any fun a => (frontier c n y).any (shared a)

theorem compatible (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) (n : Nat) :
    compatibleStart c n x y = true := by
  obtain ⟨_,m,p⟩ := path a ax n
  obtain ⟨_,k,q⟩ := path b by' n
  rw [eq] at p
  exact List.any_eq_true.mpr ⟨_,m,List.any_eq_true.mpr ⟨_,k,
    Bool.or_eq_true_iff.mpr ((List.prefix_or_prefix_of_prefix p q).imp
      List.isPrefixOf_iff_prefix.mpr List.isPrefixOf_iff_prefix.mpr)⟩⟩



def crosses (c : Config) (n m : Nat) (x y : List Atom) :=
  conflict c n x y && compatibleStart c m x y

def openChoice (c : Config) (n m : Nat) : List (List Atom) → Bool
  | [] => false
  | x :: xs => xs.any (crosses c n m x) || openChoice c n m xs

private theorem choose (h : openChoice c n m all = false) (l : x ∈ all) (r : y ∈ all)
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
    · exact (bad _ v (Bool.and_eq_true_iff.mpr
        ⟨conflict_of n a b eq,compatible a ax b by' eq m⟩)).elim
    · exact (bad _ u (Bool.and_eq_true_iff.mpr
        ⟨conflict_of n b a eq.symm,compatible b by' a ax eq.symm m⟩)).elim
    · exact ih k u v

def sites (c : Config) (n m : Nat) :=
  (Nesting.remaining c n).filter fun nt =>
    !((rows c nt).all (anchored c)) || openChoice c n m (rows c nt)


def Open (c : Config) (n m : Nat) (w : Stream) :=
  ∃ nt ∈ sites c n m, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ∃ x ∈ rows c nt, ∃ y ∈ rows c nt,
      Fits c env x xs ∧ Fits c env y ys ∧
      ((x ≠ y ∧ crosses c n m x y = true) ∨
        (x = y ∧ anchored c x = false ∧ xs.map width ≠ ys.map width))

theorem refineSites (h : Unresolved c n w) (m : Nat) : Open c n m w := by
  obtain ⟨nt,mem,_,_,_,_,_,region,p,q,x,l,y,r,a,b,bad⟩ := h
  have syn := syntactic_member (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_filter.mp (List.mem_filter.mp mem).1).1).1).1
  have ax := p.children syn
  have by' := q.children syn
  have eq := p.span.trans q.span.symm
  rcases bad with ⟨ne,conf⟩ | ⟨rfl,fault,diff⟩
  · have branch : openChoice c n m (rows c nt) = true := by
      cases h : openChoice c n m (rows c nt)
      · exact (ne (choose h l r a ax b by' eq)).elim
      · rfl
    exact ⟨nt,List.mem_filter.mpr ⟨mem,by simp [branch]⟩,_,_,_,_,_,region,p,q,x,l,y,r,a,b,
      .inl ⟨ne,Bool.and_eq_true_iff.mpr ⟨conf,compatible a ax b by' eq m⟩⟩⟩
  · have nonfixed : (rows c nt).all (anchored c) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact Bool.noConfusion (fault.symm.trans (List.all_eq_true.mp yes _ l))
    exact ⟨nt,List.mem_filter.mpr ⟨mem,by simp [nonfixed]⟩,_,_,_,_,_,region,p,q,_,l,_,r,a,b,
      .inr ⟨rfl,fault,diff⟩⟩

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m, Open (entry.config f) n m tokens := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Nesting.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n => refineSites (bad n)⟩

end Ecma262.Runtime.SourceAgreement.Localization.Categories
