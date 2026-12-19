module

public import Ecma262.Runtime.SourceAgreement.Localization.Concise

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar LexicalAudit Layouts Nesting Comma

def Only (ts : Stream) := ts.all mark = true

theorem comma (yes : mark t = true) : stamp t = (0,1) := by
  rw [stamp,beq_iff_eq.mp yes];rfl

theorem Only.depth (ok : Only ts) : Nesting.depth ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
    rw [cons,comma h,ih k];rfl

theorem Only.nonempty (ok : Only ts) (ne : ts ≠ []) :
    ∃ t tail, ts = t :: tail ∧ mark t = true := by
  cases ts with
  | nil => contradiction
  | cons => exact ⟨_,_,rfl,(Bool.and_eq_true_iff.mp ok).1⟩

theorem Only.last (ok : Only ts) (ne : ts ≠ []) :
    ∃ t pre, ts = pre ++ [t] ∧ mark t = true := by
  obtain ⟨pre,t,h⟩ := (List.eq_nil_or_concat ts).resolve_left ne
  rw [List.concat_eq_append] at h
  subst ts
  exact ⟨_,_,rfl,List.all_eq_true.mp ok _ (by simp)⟩

private def slot : Atom → Bool
  | .call nt _ => nt == .Elision
  | .word w => w == [44]
  | _ => false

private theorem slots (mem : r ∈ productions c .Elision) : r.rhs.all slot = true :=
  List.all_eq_true.mp (show (productions c .Elision).all (fun r => r.rhs.all slot) = true from rfl)
    _ mem

private theorem only (d : Derivation c (productions c) env body ts rest)
    (valid : body.all slot = true) : Only (d.forest.flatMap Node.span) := by
  induction d with
  | done => rfl
  | word eq _ ih =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp valid
    simp [slot] at h
    subst_vars
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h,ih k⟩
  | call mem _ sub _ _ first second =>
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp valid
    simp [slot] at h
    subst_vars
    have inside := first (slots mem)
    rw [List.append_cancel_right sub.forest_span] at inside
    rw [Derivation.forest,List.flatMap_cons,Node.span,Only,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨inside,second k⟩
  | _ => contradiction

theorem elision (h : Licensed c .Elision env ts rest xs) : Only ts ∧ ts ≠ [] := by
  have ne : ts ≠ [] := fun eq => by
    subst ts
    have bad := nullable h
    contradiction
  obtain ⟨_,m,_,_,d,rfl⟩ := h
  have all := only d (slots m)
  rw [List.append_cancel_right d.forest_span] at all
  exact ⟨all,ne⟩

def Nonempty (ts : Stream) :=
  ts ≠ [] ∧ ∀ t tail, ts = t :: tail → mark t ≠ true

theorem nonempty (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs)
    (ok : free false nt = true) : Nonempty ts := by
  have p := covered syn h
  simp only [free,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨fun eq => Bool.noConfusion (ok.1.symm.trans (p.empty eq)),
    fun t tail eq yes => Bool.noConfusion (ok.2.symm.trans (p.first t tail eq yes))⟩

theorem cut (a : Only left) (b : Only right) (p : Nonempty xs) (q : Nonempty ys)
    (eq : left ++ xs = right ++ ys) : left = right ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,k⟩ | ⟨extra,rfl,k⟩
  · cases extra with
    | nil => simp [k]
    | cons u tail =>
      rw [Only,List.all_append] at b
      have next : Only (u :: tail) := (Bool.and_eq_true_iff.mp b).2
      exact (p.2 _ _ k (Bool.and_eq_true_iff.mp next).1).elim
  · cases extra with
    | nil => simp [k]
    | cons u tail =>
      rw [Only,List.all_append] at a
      have next : Only (u :: tail) := (Bool.and_eq_true_iff.mp a).2
      exact (q.2 _ _ k (Bool.and_eq_true_iff.mp next).1).elim

/-- An elided element may expose leading commas, but no later commas.
A list separator is consequently the last exposed comma immediately
following a non-comma token. -/
def Leading (ts : Stream) :=
  ∀ pre t post, ts = pre ++ t :: post → depth pre = 0 → mark t = true → Only pre

theorem leading (all : Only xs) (body : Hidden 1 ys) : Leading (xs ++ ys) := by
  intro pre t post eq zero yes
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,k⟩|⟨extra,rfl,_⟩
  · rw [add,all.depth,Int.zero_add] at zero
    exact (body extra t post k zero (by rw [comma yes])).elim
  · unfold Only at all
    rw [List.all_append] at all
    exact (Bool.and_eq_true_iff.mp all).1


structure Listed (ts : Stream) : Prop where
  balance : depth ts = 0
  present : ts ≠ []
  last : ∀ t pre, ts = pre ++ [t] → mark t ≠ true

theorem listed (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs)
    (ok : free true nt = true) (zero : delta nt = 0) : Listed ts := by
  have p := covered syn h
  simp only [free,ite_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨(summary h syn).balance.trans zero,
    fun eq => Bool.noConfusion (ok.1.symm.trans (p.empty eq)),
    fun t pre eq yes => Bool.noConfusion (ok.2.symm.trans (p.last t pre eq yes))⟩

theorem Listed.different (p : Listed ts) (yes : mark t = true) :
    ¬Leading (ts ++ t :: right) := by
  intro h
  obtain ⟨_,_,eq,k⟩ := (h _ _ _ rfl p.balance yes).last p.present
  exact p.last _ _ eq k

theorem Listed.noRun (p : Listed ts) (e : ts = left ++ suffix) (all : Only suffix) :
    suffix = [] := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,pre,rfl,k⟩ := all.last ne
  rw [←List.append_assoc] at e
  exact p.last _ _ e k

private theorem shorter (p : Listed left) (q : Listed right)
    (a : mark t = true) (b : mark u = true) (tail : Leading xs)
    (eq : right = left ++ extra) (rest : t :: xs = extra ++ u :: ys) :
    extra = [] := by
  cases extra with
  | nil => rfl
  | cons v more =>
    obtain ⟨rfl,e⟩ := List.cons.inj rest
    have zero := q.balance
    rw [eq,add,p.balance,cons,comma a] at zero
    have all := tail more u ys e (by simp at zero;exact zero) b
    exact q.noRun eq (Bool.and_eq_true_iff.mpr ⟨a,all⟩)

theorem split (p : Listed left) (q : Listed right)
    (a : mark t = true) (b : mark u = true) (x : Leading xs) (y : Leading ys)
    (eq : left ++ t :: xs = right ++ u :: ys) :
    left = right ∧ t = u ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,k,h⟩ | ⟨extra,k,h⟩
  · obtain rfl := shorter p q a b x k h
    simp at k h
    exact ⟨k.symm,h⟩
  · obtain rfl := shorter q p b a y k h
    simp at k h
    exact ⟨k,h.1.symm,h.2.symm⟩

end Ecma262.Runtime.SourceAgreement.Localization.Holes
