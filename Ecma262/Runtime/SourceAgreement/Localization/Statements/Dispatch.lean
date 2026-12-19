module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Labels

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch
open Grammar Layouts Heads

theorem child {names : List NT} {args : NT → List Argument} (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (rule : rows c nt = names.map (fun k => [Atom.call k (args k)])) :
    ∃ k ∈ names, ∃ sub, xs = [.production k ts (bindArgs c env (args k)) sub] ∧
      Licensed c k (bindArgs c env (args k)) ts rest sub := by
  obtain ⟨_,m,h⟩ := layout syn p
  rw [rule] at m
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp m
  have span := p.span
  have sup := p.children syn
  cases h with
  | call _ _ tail =>
    cases tail
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
    subst ts
    cases sup.head with
    | call _ lic => exact ⟨_,mem,_,rfl,lic⟩

theorem asyncHead (p : Licensed c nt env ts rest xs)
    (m : nt ∈ [NT.AsyncFunctionDeclaration,.AsyncGeneratorDeclaration]) :
    identify (ts ++ more) = .HoistableDeclaration := by
  obtain ⟨r,mem,_,_,d,_⟩ := p
  have head : ∃ tail, r.rhs = Atom.word Operators.asyncWord :: .noLT :: .word funWord :: tail := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · change r ∈ rulesAsyncFunctionDeclaration at mem
      simp only [rulesAsyncFunctionDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> exact ⟨_,rfl⟩
    · change r ∈ rulesAsyncGeneratorDeclaration at mem
      simp only [rulesAsyncGeneratorDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨_,eq⟩ := head
  rw [eq] at d
  generalize e : ts ++ rest = input at d
  cases d with
  | word h d =>
    cases d with
    | noLT line d =>
      cases d with
      | word k d =>
        obtain ⟨_,rfl⟩ := d.suffix
        rw [←List.cons_append,←List.cons_append] at e
        cases List.append_cancel_right e
        rw [sameLine] at line
        simp only [sameLine,List.cons_append,identify,start,Chains.spellingOf,colonTest,Counter.label,
          Nesting.stamp,h,k,ahead,asyncTest,line]
        rfl

def fnArgs := [Argument.pass .Yield,.pass .Await,.pass .Default]

theorem hoistable (p : Licensed c .HoistableDeclaration env ts rest xs) :
    identify (ts ++ more) = .HoistableDeclaration := by
  obtain ⟨k,m,_,_,lic⟩ := child (names := [NT.FunctionDeclaration,.GeneratorDeclaration,
    .AsyncFunctionDeclaration,.AsyncGeneratorDeclaration]) (args := fun _ => fnArgs) p rfl rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact plain lic (by decide) rfl (by decide)
  · exact plain lic (by decide) rfl (by decide)
  · exact asyncHead lic (.head _)
  · exact asyncHead lic (.tail _ (.head _))

def args : NT → List Argument
  | .VariableStatement | .ExpressionStatement | .ContinueStatement | .BreakStatement
  | .ReturnStatement | .ThrowStatement => Holes.args
  | .DebuggerStatement | .EmptyStatement => []
  | _ => yAr

theorem statement (p : Licensed c .Statement env ts rest xs) :
    let k := identify (ts ++ rest)
    k ∈ Heads.statements ∧ ∃ sub, xs = [.production k ts (bindArgs c env (args k)) sub] ∧
      Licensed c k (bindArgs c env (args k)) ts rest sub := by
  obtain ⟨k,m,_,e,h⟩ := child (names := Heads.statements) (args := args) p rfl rfl
  have which : identify (ts ++ rest) = k := by
    simp only [Heads.statements,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact expression h
      | exact Heads.labelled (more := rest) h
      | exact plain h (by decide) rfl (by decide)
  exact which.symm ▸ ⟨m,_,e,h⟩

theorem stable : Stable .Statement := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,_,rfl,_⟩ := statement p
  obtain ⟨_,_,rfl,_⟩ := statement q
  exact ⟨rfl,rfl⟩

def declArgs (nt : NT) :=
  if nt = .LexicalDeclaration then [Argument.on .In,.pass .Yield,.pass .Await]
  else [.pass .Yield,.pass .Await,.off .Default]

theorem declaration (p : Licensed c .Declaration env ts rest xs) :
    ∃ k ∈ [NT.HoistableDeclaration,.ClassDeclaration,.LexicalDeclaration],
      identify (ts ++ rest) = (if k = .LexicalDeclaration then .ExpressionStatement else k) ∧
      ∃ sub, xs = [.production k ts (bindArgs c env (declArgs k)) sub] ∧
        Licensed c k (bindArgs c env (declArgs k)) ts rest sub := by
  obtain ⟨k,m,_,e,h⟩ := child (names := [NT.HoistableDeclaration,.ClassDeclaration,.LexicalDeclaration])
    (args := declArgs) p rfl rfl
  refine ⟨_,m,?_,_,e,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact hoistable h
  · exact plain (k := .ClassDeclaration) h (by decide) rfl (by decide)
  · exact lex h

theorem overlap (p : Licensed c .Statement env ts rest xs) (q : Licensed c .Declaration env' ts rest ys) :
    (∃ sub, Licensed c .ExpressionStatement (bindArgs c env Holes.args) ts rest sub) ∧
    ∃ sub, Licensed c .LexicalDeclaration (bindArgs c env' [.on .In,.pass .Yield,.pass .Await]) ts rest sub := by
  obtain ⟨m,_,_,h⟩ := statement p
  obtain ⟨k,mem,e,_,_,lic⟩ := declaration q
  rw [e] at m h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (show NT.HoistableDeclaration ∉ Heads.statements by decide) m |>.elim
  · exact (show NT.ClassDeclaration ∉ Heads.statements by decide) m |>.elim
  · exact ⟨⟨_,h⟩,_,lic⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch
