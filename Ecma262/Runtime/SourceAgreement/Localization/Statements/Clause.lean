module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.NoLabels

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
open Grammar Layouts Nesting Chains

def init (n : Nat) (m : Marks) : Cursor := ⟨0,false,n,m⟩

theorem reset (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (yes : allowed nt) (n : Nat) (m : Marks) :
    scan (init n m) ts = init (n + ts.length) m := by
  have h := noLabels p syn yes (init n m) rfl rfl
  have dep := (summary p syn).balance.trans (checked (c := c) syn yes (prev := false) rfl).1
  have a : (scan (init n m) ts).level = 0 := by rw [level,dep];rfl
  have b : (scan (init n m) ts).pos = n + ts.length := length _ _
  obtain ⟨prev,marks⟩ := h
  generalize scan (init n m) ts = t at *
  cases t
  simp only [init] at prev marks a b ⊢
  subst_vars
  rfl

def code (d : Bool) := if d then [100,101,102,97,117,108,116] else [99,97,115,101]

theorem initial (n : Nat) (m : Marks) (e : t.text.map Fin.val = code d) :
    advance (init n m) t = init (n+1) (marked m n d) := by
  unfold advance stamp spellingOf
  rw [e]
  cases d <;> rfl

theorem colon (n : Nat) (m : Marks) (e : t.text.map Fin.val = [58]) :
    advance (init n m) t = init (n+1) m := by
  unfold advance stamp spellingOf
  rw [e]
  rfl

def statements := [Atom.call .StatementList yAr]

theorem tail (n : Nat) (m : Marks) (p : Fits c env row xs)
    (present : row = [] ∨ row = statements) :
    scan (init n m) (xs.flatMap Node.span) = init (n + (xs.flatMap Node.span).length) m := by
  rcases present with rfl|rfl
  · cases p;rfl
  · unfold statements at p
    cases p with
    | call syn lic last =>
      cases last
      simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
        using reset lic syn rfl n m

def single (d : Bool) := if d then [Atom.word (code true),.word [58]] else headRow

theorem clause (p : Licensed c (if d then .DefaultClause else .CaseClause) env ts rest xs)
    (n : Nat) (m : Marks) :
    scan (init n m) ts = init (n + ts.length) (marked m n d) := by
  have syn : LexicalAudit.syntactic (if d then .DefaultClause else .CaseClause) := by cases d <;> rfl
  obtain ⟨_,memb,h⟩ := layout syn p
  have eq : rows c (if d then .DefaultClause else .CaseClause) =
      [single d,single d ++ statements] := by cases d <;> rfl
  rw [eq] at memb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at memb
  obtain ⟨row,g,present⟩ : ∃ row, Fits c env (single d ++ row) xs ∧ (row = [] ∨ row = statements) := by
    rcases memb with rfl|rfl
    · exact ⟨[],by rw [List.append_nil];exact h,.inl rfl⟩
    · exact ⟨_,h,.inr rfl⟩
  rw [←p.span]
  cases d
  · change Fits c env (.word (code false) :: expr :: .word [58] :: row) xs at g
    obtain ⟨t,_,rfl,e,g⟩ := Holes.stripWord g
    unfold expr at g
    cases g with
    | call syn lic rest =>
      obtain ⟨u,_,rfl,f,rest⟩ := Holes.stripWord rest
      simp only [List.flatMap_cons,Node.span,List.singleton_append,next,initial _ _ e,append,
        reset lic syn rfl,colon _ _ f,tail _ _ rest present,List.length_cons,List.length_append]
      congr 1
      omega
  · change Fits c env (.word (code true) :: .word [58] :: row) xs at g
    obtain ⟨t,_,rfl,e,g⟩ := Holes.stripWord g
    obtain ⟨u,_,rfl,f,g⟩ := Holes.stripWord g
    simp only [List.flatMap_cons,Node.span,List.singleton_append,next,initial _ _ e,
      colon _ _ f,tail _ _ g present,List.length_cons]
    congr 1
    omega

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
