module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Trailing

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
open Grammar Layouts

def switchWord := [115,119,105,116,99,104]
def doWord := [100,111]
def forWord := [102,111,114]
def whileWord := [119,104,105,108,101]

def first (word : List Nat) (row : List Atom) := row.head? == some (.word word)

theorem begins (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (valid : (rows c nt).all (first w)) : ∃ t more, ts = t :: more ∧ t.text.map Fin.val = w := by
  obtain ⟨_,m,f⟩ := layout syn p
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp valid _ m))
  obtain ⟨t,_,rfl,e,_⟩ := Holes.stripWord f
  rw [←p.span]
  exact ⟨t,_,rfl,e⟩

def Control (c : Config) (ts rest : Stream) :=
  ∃ t tail, ts = t :: tail ∧
    if t.text.map Fin.val = switchWord then ∃ env xs, Licensed c .SwitchStatement env ts rest xs
    else if t.text.map Fin.val = doWord then ∃ env xs, Licensed c .DoWhileStatement env ts rest xs
    else Lead c ts rest

theorem regular (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (valid : (rows c nt).all (first w)) (a : w ≠ switchWord) (b : w ≠ doWord)
    (head : Lead c ts rest) : Control c ts rest := by
  obtain ⟨t,_,e,k⟩ := begins p syn valid
  exact ⟨t,_,e,by rw [k,ite_eq_right a,ite_eq_right b];exact head⟩

theorem parts (p : Licensed c .BreakableStatement env ts rest xs) : Control c ts rest := by
  obtain ⟨_,m,_,_,lic⟩ := Dispatch.child (names := [NT.IterationStatement,.SwitchStatement])
    (args := fun _ => yAr) p rfl rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨_,mem,_,_,loop⟩ := Dispatch.child (names := [NT.DoWhileStatement,.WhileStatement,
      .ForStatement,.ForInOfStatement]) (args := fun _ => yAr) lic rfl rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · obtain ⟨t,_,e,k⟩ := begins (w := doWord) loop rfl rfl
      exact ⟨t,_,e,by rw [k];exact ⟨_,_,loop⟩⟩
    · exact regular (w := whileWord) loop rfl rfl (by decide) (by decide) (whileLoop loop)
    · exact regular (w := forWord) loop rfl rfl (by decide) (by decide) (forLoop loop (by decide))
    · refine regular (w := forWord) loop rfl ?_ (by decide) (by decide) (forLoop loop (by decide))
      cases c with
      | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  · obtain ⟨t,_,e,k⟩ := begins (w := switchWord) lic rfl rfl
    exact ⟨t,_,e,by rw [k];exact ⟨_,_,lic⟩⟩

theorem breakable (p : Licensed c .BreakableStatement env ts rest xs)
    (q : Licensed c .BreakableStatement env' us suffix ys)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (small : Below ts.length) : ts = us := by
  obtain ⟨t,_,rfl,x⟩ := parts p
  obtain ⟨u,_,rfl,y⟩ := parts q
  cases (List.cons.inj eq).1
  split at x
  · rename_i h
    rw [ite_eq_left h] at y
    obtain ⟨_,_,left⟩ := x
    obtain ⟨_,_,right⟩ := y
    exact switchPrefix left right eq a b
  · rename_i h
    rw [ite_eq_right h] at y
    split at x
    · rename_i e
      rw [ite_eq_left e] at y
      obtain ⟨_,_,left⟩ := x
      obtain ⟨_,_,right⟩ := y
      exact doUnique left right eq a b small
    · rename_i e
      rw [ite_eq_right e] at y
      exact x.unique y eq a b small

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
