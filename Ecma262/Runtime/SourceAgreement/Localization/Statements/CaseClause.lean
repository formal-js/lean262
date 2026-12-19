module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Scope

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting

def Stable (nt : NT) :=
  ∀ {c env ts rest xs ys}, Licensed c nt env ts rest xs → Licensed c nt env ts rest ys →
    xs.map tag = ys.map tag ∧ xs.map width = ys.map width

theorem Stable.excludes (h : Stable nt) : ¬Reachable.Diverges c w nt := by
  rintro ⟨_,_,_,_,_,_,p,q,bad⟩
  exact bad (h p q)

def yAr := [Argument.pass .Yield,.pass .Await,.pass .Return]
def expr := Atom.call .Expression [.on .In,.pass .Yield,.pass .Await]
def headRow := [Atom.word [99,97,115,101],expr,.word [58]]
def caseRow (tail : Stream) :=
  if tail.isEmpty then headRow else headRow ++ [.call .StatementList yAr]
def caseWidths (pre tail : Stream) :=
  if tail.isEmpty then [1,pre.length,1] else [1,pre.length,1,tail.length]

/-- The separator is an unmatched colon. A conditional expression
can contain arbitrarily many nested question marks and colons. -/
theorem caseParts (h : Licensed c .CaseClause env ts rest xs) :
    ∃ t pre colon tail, ts = t :: (pre ++ colon :: tail) ∧ depth pre = 0 ∧
      Counter.walk 0 0 pre = some 0 ∧ Counter.Break colon ∧
      Fits c env (caseRow tail) xs ∧ xs.map width = caseWidths pre tail := by
  obtain ⟨row,m,f⟩ := layout rfl h
  change row ∈ [headRow,headRow ++ [.call .StatementList yAr]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have span := h.span
  rcases m with rfl|rfl
  · have g := f
    unfold headRow expr at f
    obtain ⟨t,_,rfl,_,a⟩ := Holes.stripWord f
    cases a with
    | @call _ _ pre _ _ _ _ s e b =>
      obtain ⟨k,_,rfl,w,r⟩ := Holes.stripWord b
      cases r
      exact ⟨t,pre,k,[],span.symm,(summary e s).balance,Counter.complete rfl s e,
        by rw [Counter.Break,Counter.label,w];rfl,g,rfl⟩
  · have g := f
    change Fits c env [.word _,.call _ _,.word _,.call _ _] _ at f
    obtain ⟨t,_,rfl,_,a⟩ := Holes.stripWord f
    cases a with
    | @call _ _ pre _ _ _ _ s e b =>
      obtain ⟨k,_,rfl,w,r⟩ := Holes.stripWord b
      cases r with
      | @call _ _ body _ _ _ _ _ lic r =>
        cases r
        have nonempty : body.isEmpty = false := by
          cases body
          · exact (Bool.false_ne_true (nullable lic)).elim
          · rfl
        exact ⟨t,pre,k,body,by simpa [Node.span] using span.symm,
          (summary e s).balance,Counter.complete rfl s e,
          by rw [Counter.Break,Counter.label,w];rfl,
          by rw [caseRow,nonempty];exact g,by rw [caseWidths,nonempty];rfl⟩

theorem caseClause : Stable .CaseClause := by
  intro _ _ _ _ _ _ p q
  obtain ⟨_,_,_,_,rfl,d,w,c,f,s⟩ := caseParts p
  obtain ⟨_,_,_,_,eq,e,v,k,g,t⟩ := caseParts q
  obtain ⟨rfl,rfl,rfl⟩ := Counter.cut d e w v c k (List.cons.inj eq).2
  exact ⟨f.tags.trans g.tags.symm,s.trans t.symm⟩

end Ecma262.Runtime.SourceAgreement.Localization.Statements
