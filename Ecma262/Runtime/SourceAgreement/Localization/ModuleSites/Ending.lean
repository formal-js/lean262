module

public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Heads
public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Item

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export
open Grammar Layouts Statements

/-- The right edge of an export is determined by its first visible
semicolon, or by the extent of a single function or class. -/
def Ending (c : Config) (ts rest : Stream) :=
  match head (ts ++ rest) with
  | none => Semi ts
  | some nt => (nt = NT.HoistableDeclaration ∨ nt = NT.ClassDeclaration) ∧
    ∃ env xs, Licensed c nt env ts rest xs

def Tagged (c : Config) (ts rest : Stream) :=
  if isDefault (ts ++ rest) then ∃ t more, ts = t :: more ∧ Ending c more rest
  else Ending c ts rest

theorem Ending.unique (fn : PrefixUnique .HoistableDeclaration) (cl : PrefixUnique .ClassDeclaration)
    (p : Ending c ts rest) (q : Ending c us suffix)
    (eq : ts ++ rest = us ++ suffix) (b : Statements.Boundary n rest) (d : Statements.Boundary n suffix) :
    ts = us := by
  unfold Ending at p q
  rw [eq] at p
  generalize head (us ++ suffix) = k at p q
  cases k with
  | none =>
    exact Semi.unique p q eq
  | some nt =>
    obtain ⟨tag,_,_,a⟩ := p
    obtain ⟨_,_,_,z⟩ := q
    rcases tag with rfl|rfl
    · exact fn a z eq b d
    · exact cl a z eq b d

theorem Tagged.unique (fn : PrefixUnique .HoistableDeclaration) (cl : PrefixUnique .ClassDeclaration)
    (p : Tagged c ts rest) (q : Tagged c us suffix)
    (eq : ts ++ rest = us ++ suffix) (b : Statements.Boundary n rest) (d : Statements.Boundary n suffix) :
    ts = us := by
  unfold Tagged at p q
  rw [eq] at p
  split at p <;> rename_i yes
  · rw [ite_eq_left yes] at q
    obtain ⟨_,_,rfl,p⟩ := p
    obtain ⟨_,_,rfl,q⟩ := q
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    exact congrArg (List.cons _) (p.unique fn cl q e b d)
  · rw [ite_eq_right yes] at q
    exact p.unique fn cl q eq b d

private theorem strip (d : Derivation c (productions c) env (.word w :: row) (ts ++ rest) rest) :
    ∃ t more, ts = t :: more ∧ t.text.map Fin.val = w ∧
      Nonempty (Derivation c (productions c) env row (more ++ rest) rest) := by
  generalize eq : ts ++ rest = input at d
  cases d with
  | word h next =>
    refine ⟨_,next.forest.flatMap Node.span,?_,h,⟨?_⟩⟩
    · apply List.append_cancel_right (bs := rest)
      rw [eq,List.cons_append,next.forest_span]
    · rw [next.forest_span]
      exact next

private theorem call (d : Derivation c (productions c) env [.call nt args] (ts ++ rest) rest) :
    ∃ params xs, Licensed c nt params ts rest xs := by
  generalize eq : ts ++ rest = input at d
  cases d with
  | call m e sub h next =>
    cases next
    cases List.append_cancel_right eq
    exact ⟨_,_,_,m,e,h,sub,rfl⟩

private theorem semi (d : Derivation c (productions c) env row (ts ++ rest) rest)
    (syn : row.all LexicalAudit.syntaxAtoms)
    (ends : (forms row).all Semi.ends) : Semi ts := by
  obtain ⟨_,m,h⟩ := fits d syn
  have eq : d.forest.flatMap Node.span = ts := List.append_cancel_right d.forest_span
  rw [←eq]
  exact Semi.row h (List.all_eq_true.mp ends _ m)

private theorem plain (check : isDefault (ts ++ rest) = false ∧ head (ts ++ rest) = none)
    (yes : Semi ts) : Tagged c ts rest := by
  simp only [Tagged,Ending,check.1,check.2,Bool.false_eq_true,ite_false]
  exact yes

private theorem forFn (p : Licensed c .HoistableDeclaration env ts rest xs) : Ending c ts rest := by
  rw [Ending,(hoistable p).2]
  exact ⟨.inl rfl,_,_,p⟩

private theorem forClass (p : Licensed c .ClassDeclaration env ts rest xs) : Ending c ts rest := by
  rw [Ending,(classDecl p).2]
  exact ⟨.inr rfl,_,_,p⟩

private theorem declaration (p : Licensed c .Declaration env ts rest xs) :
    Tagged c ts rest := by
  obtain ⟨r,m,_,_,d,_⟩ := p
  change r ∈ rulesDeclaration at m
  simp only [rulesDeclaration,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨_,_,h⟩ := call d
    simp only [Tagged,(hoistable h).1,Bool.false_eq_true,ite_false]
    exact forFn h
  · obtain ⟨_,_,h⟩ := call d
    simp only [Tagged,(classDecl h).1,Bool.false_eq_true,ite_false]
    exact forClass h
  · obtain ⟨_,_,h⟩ := call d
    exact plain (lexical h) (Semi.lexical h)

private theorem tagged (start : t.text.map Fin.val = defaultWord)
    (p : Ending c ts rest) : Tagged c (t :: ts) rest := by
  unfold Tagged
  have yes : isDefault ((t :: ts) ++ rest) = true := by
    simp [isDefault,ahead,start]
  rw [ite_eq_left yes]
  exact ⟨t,ts,rfl,p⟩

theorem classify (p : Licensed c .ExportDeclaration env ts rest xs) :
    ∃ t more, ts = t :: more ∧ Tagged c more rest := by
  obtain ⟨r,m,_,_,d,_⟩ := p
  change r ∈ rulesExportDeclaration at m
  simp only [rulesExportDeclaration,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    obtain ⟨t,more,rfl,_,⟨d⟩⟩ := strip d <;> refine ⟨t,more,rfl,?_⟩
  · exact plain (direct d rfl) (semi d rfl rfl)
  · exact plain (direct d rfl) (semi d rfl rfl)
  · obtain ⟨_,_,h⟩ := call d
    exact plain (variableStmt h) (Semi.variableStatement h)
  · cases d with
    | look _ next =>
      obtain ⟨_,_,h⟩ := call next
      exact declaration h
  · obtain ⟨u,tail,rfl,e,⟨d⟩⟩ := strip d
    obtain ⟨_,_,h⟩ := call d
    exact tagged e (forFn h)
  · obtain ⟨u,tail,rfl,e,⟨d⟩⟩ := strip d
    obtain ⟨_,_,h⟩ := call d
    exact tagged e (forClass h)
  · obtain ⟨u,tail,rfl,e,⟨d⟩⟩ := strip d
    apply tagged e
    cases d with
    | look no next =>
      rw [Ending,expression no]
      exact semi next rfl rfl

end Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Export
