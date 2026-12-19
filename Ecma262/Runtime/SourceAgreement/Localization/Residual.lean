module

public import Ecma262.Runtime.SourceAgreement.Localization.EnclosedWidths

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Residual
open Grammar Layouts

/-- A direct ambiguity of projected rule layouts. The rule membership,
siblings' token spans, optional choices, and common suffix observed by
lookahead are retained alongside all certified filters. -/
def Conflict (c : Config) (n m d : Nat) (w : Stream) (nt : NT) :=
  ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ∃ x ∈ rows c nt, ∃ y ∈ rows c nt,
      Fits c env x xs ∧ Fits c env y ys ∧
      ((x ≠ y ∧ Comma.crosses c n m x y = true) ∨
        (x = y ∧ Enclosure.determined c d x = false ∧ xs.map width ≠ ys.map width))

def Located (c : Config) (n m d : Nat) (w : Stream) (ls : List NT) :=
  ∃ nt ∈ ls, Conflict c n m d w nt

def Safe (c : Config) (n m d : Nat) (nt : NT) :=
  ∀ w, ¬ Conflict c n m d w nt

theorem Located.refine (h : Located c n m d w ls) (exclude : NT → Bool)
    (proof : ∀ nt, exclude nt = true → Safe c n m d nt) :
    Located c n m d w (ls.filter fun nt => !exclude nt) := by
  obtain ⟨nt,mem,bad⟩ := h
  exact ⟨nt,List.mem_filter.mpr ⟨mem,by
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun yes => proof nt yes w bad⟩,bad⟩

theorem located (h : Enclosure.Open c n m d w) :
    Located c n m d w (Enclosure.sites c n m d) := h

theorem equal_layout (yes : Safe c n m d nt)
    (syn : LexicalAudit.syntactic nt = true)
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys) :
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width := by
  obtain ⟨x,l,a⟩ := layout syn p
  obtain ⟨y,r,b⟩ := layout syn q
  have eq := p.span.trans q.span.symm
  have site : Interval (ts ++ rest) (ts ++ rest) := by
    exact ⟨[],[],by simp⟩
  have k : x = y := by
    apply Classical.byContradiction
    intro ne
    have crossed : Comma.crosses c n m x y = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨conflict_of n a b eq,Categories.compatible a (p.children syn) b (q.children syn) eq m⟩,
        Comma.edge_agree a b eq true⟩,Comma.edge_agree a b eq false⟩
    exact yes _ ⟨_,_,_,_,_,site,p,q,_,l,_,r,a,b,.inl ⟨ne,crossed⟩⟩
  subst y
  refine ⟨a.tags.trans b.tags.symm,?_⟩
  apply Classical.byContradiction
  intro diff
  have no := Bool.eq_false_iff.mpr (fun good => diff (Enclosure.widths a b (n := d) good eq))
  exact yes _ ⟨_,_,_,_,_,site,p,q,_,l,_,r,a,b,.inr ⟨rfl,no,diff⟩⟩

end Ecma262.Runtime.SourceAgreement.Localization.Residual
