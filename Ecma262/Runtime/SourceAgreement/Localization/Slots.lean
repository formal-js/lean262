module

public import Ecma262.Runtime.SourceAgreement.Localization.Layouts

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Layouts
open Grammar LexicalAudit SourceRejection SourceCode

def separate (c : Config) : List (List Atom) → Bool
  | [] => true
  | x :: xs => !(xs.any (compatible c x)) && separate c xs

theorem compatible_equal (h : separate c all = true) (l : x ∈ all) (r : y ∈ all)
    (a : Fits c env x xs) (b : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y := by
  induction all with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨none,tail⟩ := Bool.and_eq_true_iff.mp h
    have absent : rest.any (compatible c head) = false := by simpa using none
    have bad := List.any_eq_false.mp absent
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (bad _ v (a.compatible b eq)).elim
    · exact (bad _ u (b.compatible a eq.symm)).elim
    · exact ih tail u v

theorem choice (syn : syntactic nt = true)
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys)
    (ne : xs.map tag ≠ ys.map tag) : separate c (rows c nt) = false := by
  obtain ⟨_,l,a⟩ := layout syn p
  obtain ⟨_,r,b⟩ := layout syn q
  apply Bool.eq_false_iff.mpr
  intro h
  have same := compatible_equal h l r a b (p.span.trans q.span.symm)
  exact ne (by rw [a.tags,b.tags,same])

def candidates (c : Config) :=
  (Localization.candidates c).filter fun nt => !separate c (rows c nt) || canSplit c nt

set_option maxRecDepth 8192 in
theorem syntactic_member (mem : nt ∈ Localization.candidates c) : syntactic nt = true := by
  have checked : symbols.all syntactic = true := by rfl
  exact List.all_eq_true.mp checked nt (List.mem_filter.mp mem).1

theorem local_fork (h : SyntaxFork c w) :
    ∃ nt ∈ candidates c, ∃ env ts rest xs ys,
      Interval w (ts ++ rest) ∧
      Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
      ((separate c (rows c nt) = false ∧ xs.map tag ≠ ys.map tag) ∨
        (canSplit c nt = true ∧ xs.map tag = ys.map tag ∧ xs.map width ≠ ys.map width)) := by
  obtain ⟨nt,member,env,ts,rest,xs,ys,region,p,q,l|r⟩ := h
  · have fail := choice (syntactic_member member) p q l.2
    refine ⟨nt,List.mem_filter.mpr ⟨member,?_⟩,_,_,_,_,_,region,p,q,.inl ⟨fail,l.2⟩⟩
    simp [fail]
  · refine ⟨nt,List.mem_filter.mpr ⟨member,?_⟩,_,_,_,_,_,region,p,q,.inr r⟩
    simp [r.1]

end Ecma262.Runtime.SourceAgreement.Localization.Layouts
