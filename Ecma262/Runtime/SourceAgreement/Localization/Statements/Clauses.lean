module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Clause

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
open Grammar Layouts

def many := Atom.call .CaseClauses yAr
def one := Atom.call .CaseClause yAr
def other := Atom.call .DefaultClause yAr

def spanRow (k : Nat) := if k = 0 then [one] else [many,one]
def lengths (k len : Nat) := if k = 0 then [len] else [k,len-k]
def result (n : Nat) (m : Marks) (k : Nat) : Marks :=
  ⟨some (n+k),m.firstCase.or (some n),m.lastDefault⟩

theorem positive (p : Licensed c nt env ts rest xs)
    (h : Chart.LexicalTotal.Rank.nullable nt = false) : 0 < ts.length := by
  cases ts
  · have e := nullable p
    rw [h] at e;contradiction
  · exact Nat.zero_lt_succ _

theorem clauses (p : Licensed c .CaseClauses env ts rest xs) (n : Nat) (m : Marks) :
    ∃ k, scan (init n m) ts = init (n + ts.length) (result n m k) ∧
      Fits c env (spanRow k) xs ∧ xs.map width = lengths k ts.length := by
  obtain ⟨row,mem,h⟩ := layout rfl p
  change row ∈ [[one],[many,one]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have span := p.span
  rcases mem with rfl|rfl
  · have g := h
    unfold one at h
    cases h with
    | call _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
      subst ts
      exact ⟨0,clause (d := false) lic n m,g,rfl⟩
  · have g := h
    unfold many one at h
    cases h with
    | @call _ _ front _ sub _ _ _ head more =>
      obtain ⟨prev,scanned,_,_⟩ := clauses head n m
      cases more with
      | @call _ _ back _ _ _ _ _ last tail =>
        cases tail
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
        subst ts
        have ne := Nat.ne_of_gt (positive head rfl)
        refine ⟨front.length,?_,by rw [spanRow,ite_eq_right ne];exact g,?_⟩
        · rw [append,scanned,clause (d := false) last,List.length_append,Nat.add_assoc]
          cases m with
          | mk a b d => cases b <;> rfl
        · rw [lengths,ite_eq_right ne,List.length_append,Nat.add_sub_cancel_left]
          rfl
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem caseClauses : Stable .CaseClauses := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,a,f,b⟩ := clauses p 0 {}
  obtain ⟨_,u,g,v⟩ := clauses q 0 {}
  have eq := congrArg (fun s => s.marks.lastCase) (a.symm.trans u)
  simp only [init,result,Nat.zero_add,Option.some.injEq] at eq
  cases eq
  exact ⟨f.tags.trans g.tags.symm,b.trans v.symm⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
