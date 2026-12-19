module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Loops
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.TryPrefix
public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Declarations
public import Ecma262.Runtime.SourceAgreement.Localization.ModuleSites.Prefix

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting

theorem command (p : Licensed c nt env ts rest xs) (q : Licensed c nt env' us suffix ys)
    (m : nt ∈ Heads.statements) (eq : ts ++ rest = us ++ suffix)
    (a : Boundary n rest) (b : Boundary n suffix) (small : Below ts.length) : ts = us := by
  simp only [Heads.statements,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have block {c env ts rest xs} (h : Licensed c .BlockStatement env ts rest xs) :
        Closed ts := ⟨Enclosure.intact h rfl (n := 1) rfl,(summary h rfl).balance⟩
    exact (block p).unique (block q) eq
  all_goals first
    | exact (ifUnique p q eq a b Sites.functionUnique small).1
    | exact Control.breakable p q eq a b small
    | exact (Control.withStatement p).unique (Control.withStatement q) eq a b small
    | exact Control.labelledUnique p q eq a b Sites.functionUnique small
    | exact tryPrefix p q eq a b
    | exact (Semi.direct p rfl rfl).unique (Semi.direct q rfl rfl) eq

theorem statementPrefix : PrefixUnique .Statement := by
  suffices all : ∀ bound, Below bound from
    fun {_ _ _ _ _ _ _ _ _ _} p q eq a b => all _ p q eq a b (Nat.lt_succ_self _)
  intro bound
  induction bound with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt
    omega
  | succ limit ih =>
    intro c env env' ts us rest suffix xs ys n p q eq a b lt
    obtain ⟨m,_,_,x⟩ := Dispatch.statement p
    obtain ⟨_,_,_,y⟩ := Dispatch.statement q
    rw [eq] at m x
    refine command x y m eq a b ?_
    intro _ _ _ _ _ _ _ _ _ _ p q e l r low
    exact ih p q e l r (by omega)

theorem ifStable : Stable .IfStatement :=
  ifStatement Sites.functionUnique statementPrefix

def Item (c : Config) (k : NT) (ts rest : Stream) :=
  if k = .ClassDeclaration then ∃ env xs, Licensed c .ClassDeclaration env ts rest xs
  else if k = .HoistableDeclaration then ∃ env xs, Licensed c .HoistableDeclaration env ts rest xs
  else if k = .ExpressionStatement then Semi ts
  else ∃ env xs, Licensed c .Statement env ts rest xs

theorem item (p : Licensed c .StatementListItem env ts rest xs) :
    Item c (Heads.identify (ts ++ rest)) ts rest := by
  obtain ⟨_,m,_,_,lic⟩ := Dispatch.child (names := [NT.Statement,.Declaration])
    (args := fun nt => if nt = .Statement then yAr else Holes.args) p rfl rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨mem,_,_,x⟩ := Dispatch.statement lic
    unfold Item
    split
    · rename_i bad
      rw [bad] at mem
      exact (show NT.ClassDeclaration ∉ Heads.statements by decide) mem |>.elim
    split
    · rename_i bad
      rw [bad] at mem
      exact (show NT.HoistableDeclaration ∉ Heads.statements by decide) mem |>.elim
    split
    · rename_i expr
      rw [expr] at x
      exact Semi.direct x rfl rfl
    · exact ⟨_,_,lic⟩
  · obtain ⟨_,mem,e,_,_,d⟩ := Dispatch.declaration lic
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rw [e]
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,_,d⟩
    · exact ⟨_,_,d⟩
    · exact Semi.lexical d

/-- Lexical declarations and expressions can share a starting token.
Both shapes end at the first visible semicolon, irrespective of whether
later refinement or an early error accepts that particular shape. -/
theorem itemPrefix : PrefixUnique .StatementListItem := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq a b
  have x := item p
  have y := item q
  rw [eq] at x
  unfold Item at x y
  split at x
  · rename_i e
    rw [ite_eq_left e] at y
    obtain ⟨_,_,l⟩ := x
    obtain ⟨_,_,r⟩ := y
    exact Sites.classUnique l r eq a b
  · rename_i e
    rw [ite_eq_right e] at y
    split at x
    · rename_i h
      rw [ite_eq_left h] at y
      obtain ⟨_,_,l⟩ := x
      obtain ⟨_,_,r⟩ := y
      exact Sites.hoistableUnique l r eq a b
    · rename_i h
      rw [ite_eq_right h] at y
      split at x
      · rename_i same
        rw [ite_eq_left same] at y
        exact x.unique y eq
      · rename_i other
        rw [ite_eq_right other] at y
        obtain ⟨_,_,l⟩ := x
        obtain ⟨_,_,r⟩ := y
        exact statementPrefix l r eq a b

theorem statementList : Stable .StatementList :=
  statements Heads.itemStart itemPrefix

theorem moduleList : Stable .ModuleItemList :=
  modules Heads.moduleStart (ModuleSites.modulePrefix itemPrefix Sites.hoistableUnique Sites.classUnique)

end Ecma262.Runtime.SourceAgreement.Localization.Statements
