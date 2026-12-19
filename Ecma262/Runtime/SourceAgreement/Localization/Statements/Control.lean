module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.If
public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Header

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
open Grammar Layouts Nesting

def Lead (c : Config) (ts rest : Stream) :=
  ∃ t head body env sub, ts = t :: (head ++ body) ∧ ForSites.Enclosed head ∧
    Licensed c .Statement env body rest sub

theorem sameHeader (p : ForSites.Enclosed h) (q : ForSites.Enclosed k)
    (eq : h ++ rest = k ++ suffix) : h = k := by
  obtain ⟨t,_,op,choice,a,b⟩ := p
  obtain ⟨u,_,open',other,d,e⟩ := q
  rcases choice with rfl|⟨v,rfl,vw⟩ <;> rcases other with rfl|⟨w,rfl,ww⟩
  · exact a.unique d b e eq
  · cases (List.cons.inj eq).1
    rw [op] at ww;contradiction
  · cases (List.cons.inj eq).1
    rw [open'] at vw;contradiction
  · obtain ⟨rfl,both⟩ := List.cons.inj eq
    rw [a.unique d b e both]

theorem Lead.unique (p : Lead c ts rest) (q : Lead c us suffix)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (small : Below ts.length) : ts = us := by
  obtain ⟨_,_,_,_,_,rfl,left,x⟩ := p
  obtain ⟨_,_,_,_,_,rfl,right,y⟩ := q
  simp only [List.cons_append,List.append_assoc] at eq
  obtain ⟨rfl,both⟩ := List.cons.inj eq
  obtain rfl := sameHeader left right both
  rw [small x y (List.append_cancel_left both) a b (by simp only [List.length_cons,List.length_append];omega)]

theorem forLoop (p : Licensed c nt env ts rest xs)
    (m : nt ∈ [NT.ForStatement,.ForInOfStatement]) : Lead c ts rest := by
  obtain ⟨_,_,_,rfl,⟨t,op,inside,w,ch,d,e⟩,sub⟩ := ForSites.header p m
  rcases ch with rfl|⟨u,rfl,word⟩
  · exact ⟨t,op :: inside,_,_,_,rfl,⟨op,inside,w,.inl rfl,d,e⟩,sub⟩
  · exact ⟨t,u :: op :: inside,_,_,_,rfl,⟨op,inside,w,.inr ⟨u,rfl,word⟩,d,e⟩,sub⟩

def controlled (w : List Nat) (child : NT) :=
  [Atom.word w,.word [40],expr,.word [41],.call child yAr]

theorem control {child : NT} (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (r : rows c nt = [controlled w child]) :
    ∃ t head body sub, ts = t :: (head ++ body) ∧ ForSites.Enclosed head ∧
      Licensed c child (bindArgs c env yAr) body rest sub := by
  obtain ⟨_,m,h⟩ := layout syn p
  have sup := p.children syn
  rw [r,List.mem_singleton] at m
  subst_vars
  rw [←p.span]
  unfold controlled expr at h
  obtain ⟨t,_,rfl,_,f⟩ := Holes.stripWord h
  obtain ⟨op,_,rfl,a,g⟩ := Holes.stripWord f
  cases g with
  | @call _ _ inner _ _ _ _ _ exp k =>
    obtain ⟨cl,_,rfl,b,last⟩ := Holes.stripWord k
    cases last with
    | call _ _ tail =>
      cases tail
      cases sup.tail.tail.tail.tail.head with
      | call _ lic =>
        have closed := paren a b exp
        exact ⟨t,op :: (inner ++ [cl]),_,_,by simp [Node.span],
          ⟨op,_,a,.inl rfl,closed.1,closed.2⟩,lic⟩

theorem whileLoop (p : Licensed c .WhileStatement env ts rest xs) : Lead c ts rest := by
  obtain ⟨_,_,_,_,eq,h,l⟩ := control (w := [119,104,105,108,101]) (child := .Statement) p rfl rfl
  exact ⟨_,_,_,_,_,eq,h,l⟩

theorem withStatement (p : Licensed c .WithStatement env ts rest xs) : Lead c ts rest := by
  obtain ⟨_,_,_,_,eq,h,l⟩ := control (w := [119,105,116,104]) (child := .Statement) p rfl rfl
  exact ⟨_,_,_,_,_,eq,h,l⟩

theorem switchPrefix : PrefixUnique .SwitchStatement := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq _ _
  obtain ⟨_,_,_,_,rfl,h,x⟩ := control (w := [115,119,105,116,99,104]) (child := .CaseBlock) p rfl rfl
  obtain ⟨_,_,_,_,rfl,j,y⟩ := control (w := [115,119,105,116,99,104]) (child := .CaseBlock) q rfl rfl
  simp only [List.cons_append,List.append_assoc] at eq
  obtain ⟨rfl,both⟩ := List.cons.inj eq
  obtain rfl := sameHeader h j both
  have whole {c env ts rest xs} (p : Licensed c .CaseBlock env ts rest xs) : Closed ts :=
    ⟨Enclosure.intact p rfl (n := 0) rfl,(summary p rfl).balance⟩
  rw [(whole x).unique (whole y) (List.append_cancel_left both)]

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
