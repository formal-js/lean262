module

public import Ecma262.Runtime.SourceAgreement.Localization.Enclosure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Enclosure
open Grammar Layouts Nesting

theorem Whole.tail (p : Whole xs) (q : Whole ys)
    (a : depth xs = 0) (b : depth ys = 0)
    (eq : pre ++ xs = before ++ ys) : xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,_,k⟩|⟨extra,_,k⟩
  · rw [k,add,b] at a
    cases extra with
    | nil => exact k
    | cons t tail =>
      exact (q.present (p.proper _ _ k (List.cons_ne_nil _ _) (by omega))).elim
  · rw [k,add,a] at b
    cases extra with
    | nil => exact k.symm
    | cons t tail =>
      exact (p.present (q.proper _ _ k (List.cons_ne_nil _ _) (by omega))).elim

private def last (c : Config) (n : Nat) : List Atom → Bool
  | [.call nt _] => delta nt == 0 && (rows c nt).all (isolated c n)
  | _ => false

private theorem tailUnique (p : Fits c env slots xs) (q : Fits c env slots ys)
    (h : last c n slots = true)
    (eq : pre ++ xs.flatMap Node.span = before ++ ys.flatMap Node.span) : pre = before := by
  unfold last at h
  split at h
  · obtain ⟨zero,yes⟩ := Bool.and_eq_true_iff.mp h
    cases p with
    | call s a next =>
      cases next
      cases q with
      | call t b next =>
        cases next
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at eq
        have same := (intact a s yes).tail (intact b t yes)
          ((summary a s).balance.trans (beq_iff_eq.mp zero))
          ((summary b t).balance.trans (beq_iff_eq.mp zero)) eq
        rw [same] at eq
        exact List.append_cancel_right eq
  · contradiction

private def first (c : Config) (n : Nat) : Atom → Bool
  | .call nt _ => delta nt == 0 && (rows c nt).all (isolated c n)
  | _ => false

def determined (c : Config) (n : Nat) : List Atom → Bool
  | [] => true
  | a :: rest =>
    anchored c (a :: rest) ||
    ((!variablePart c a || last c n rest ||
      first c n a) && determined c n rest)

private theorem implied (h : anchored c slots = true) (n : Nat) :
    determined c n slots = true := by
  cases slots
  · rfl
  · rw [determined,h];rfl

theorem widths (p : Fits c env slots xs) (q : Fits c env slots ys)
    (ok : determined c n slots = true)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : xs.map width = ys.map width := by
  induction p generalizing ys with
  | done => cases q;rfl
  | word t _ ih =>
    generalize e : t.text.map Fin.val = word at q
    cases q with
    | word _ other =>
      have tails := (List.cons.inj eq).2
      refine congrArg (List.cons 1) (ih other ?_ tails)
      rw [determined] at ok
      rcases Bool.or_eq_true_iff.mp ok with h|h
      · exact implied (Bool.and_eq_true_iff.mp h).2 _
      · exact (Bool.and_eq_true_iff.mp h).2
  | token _ ih =>
    cases q with
    | token t =>
      have tails := (List.cons.inj eq).2
      refine congrArg (List.cons 1) (ih t ?_ tails)
      rw [determined] at ok
      rcases Bool.or_eq_true_iff.mp ok with h|h
      · exact implied (Bool.and_eq_true_iff.mp h).2 _
      · exact (Bool.and_eq_true_iff.mp h).2
  | @call nt args a _ _ _ _ syn p more ih =>
    rw [determined] at ok
    rcases Bool.or_eq_true_iff.mp ok with done|ok
    · exact equalWidths (.call syn p more) q done eq
    cases q with
    | @call _ _ b _ _ _ _ _ q tail =>
      rw [List.flatMap_cons,List.flatMap_cons,Node.span,Node.span] at eq
      obtain ⟨cut,next⟩ := Bool.and_eq_true_iff.mp ok
      have same : a = b := by
        rcases Bool.or_eq_true_iff.mp cut with left|right
        · rcases Bool.or_eq_true_iff.mp left with h|h
          · simp [variablePart] at h
            exact (List.append_inj eq ((p.width_one h).trans (q.width_one h).symm)).1
          · exact tailUnique more tail h eq
        · obtain ⟨zero,yes⟩ := Bool.and_eq_true_iff.mp right
          exact (intact p syn yes).unique (intact q syn yes)
            ((summary p syn).balance.trans (beq_iff_eq.mp zero))
            ((summary q syn).balance.trans (beq_iff_eq.mp zero)) eq
      subst b
      exact congrArg (List.cons a.length) (ih tail next (List.append_cancel_left eq))

def sites (c : Config) (n m d : Nat) :=
  (Comma.sites c n m).filter fun nt =>
    !((rows c nt).all (determined c d)) || Comma.choice c n m (rows c nt)



def Open (c : Config) (n m d : Nat) (w : Stream) :=
  ∃ nt ∈ sites c n m d, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ∃ x ∈ rows c nt, ∃ y ∈ rows c nt,
      Fits c env x xs ∧ Fits c env y ys ∧
      ((x ≠ y ∧ Comma.crosses c n m x y = true) ∨
        (x = y ∧ determined c d x = false ∧ xs.map width ≠ ys.map width))

theorem refineSites (h : Categories.Open c n m w) (d : Nat) : Open c n m d w := by
  obtain ⟨nt,mem,_,_,_,_,_,region,p,q,x,l,y,r,a,b,bad⟩ := h
  have syn := syntactic_member (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_filter.mp (List.mem_filter.mp mem).1).1).1).1).1
  have eq := p.span.trans q.span.symm
  rcases bad with ⟨ne,conf⟩ | ⟨rfl,_,diff⟩
  · have branch : Comma.choice c n m (rows c nt) = true := by
      cases h : Comma.choice c n m (rows c nt)
      · exact (ne (Comma.choose h l r a (p.children syn) b (q.children syn) eq)).elim
      · rfl
    have cross : Comma.crosses c n m x y = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨conf,Comma.edge_agree a b eq true⟩,Comma.edge_agree a b eq false⟩
    exact ⟨nt,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,by simp [branch]⟩,by simp [branch]⟩,
      _,_,_,_,_,region,p,q,x,l,y,r,a,b,.inl ⟨ne,cross⟩⟩
  · have fault : determined c d x = false :=
      Bool.eq_false_iff.mpr fun yes => diff (widths a b yes eq)
    have nonfixed : (rows c nt).all (determined c d) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact Bool.noConfusion (fault.symm.trans (List.all_eq_true.mp yes _ l))
    have nonfixed' : (rows c nt).all (anchored c) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact Bool.noConfusion (fault.symm.trans (implied (List.all_eq_true.mp yes _ l) d))
    exact ⟨nt,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,by simp [nonfixed']⟩,by simp [nonfixed]⟩,
      _,_,_,_,_,region,p,q,_,l,_,r,a,b,.inr ⟨rfl,fault,diff⟩⟩

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Open (entry.config f) n m d tokens := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Categories.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m => refineSites (bad n m)⟩

end Ecma262.Runtime.SourceAgreement.Localization.Enclosure
