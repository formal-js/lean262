module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Control

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
open Grammar Layouts Nesting

theorem doParts (p : Licensed c .DoWhileStatement env ts rest xs) (a : Boundary n rest) :
    ∃ t body tail sub, ts = t :: (body ++ tail) ∧ Semi tail ∧ Boundary n (tail ++ rest) ∧
      Licensed c .Statement (bindArgs c env yAr) body (tail ++ rest) sub := by
  obtain ⟨_,m,h⟩ := layout rfl p
  have sup := p.children rfl
  change _ ∈ [[Atom.word [100,111],.call .Statement yAr,.word [119,104,105,108,101],
    .word [40],expr,.word [41],.word [59]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  obtain ⟨t,_,rfl,_,f⟩ := Holes.stripWord h
  cases f with
  | @call _ _ body _ sub _ trailing _ _ last =>
    cases sup.tail.head with
    | call _ lic =>
      refine ⟨t,body,trailing.flatMap Node.span,sub,rfl,Semi.row last rfl,?_,lic⟩
      obtain ⟨u,_,rfl,w,_⟩ := Holes.stripWord last
      exact a.before (t := u) (more := _) (by rw [w];decide)

theorem doUnique (p : Licensed c .DoWhileStatement env ts rest xs)
    (q : Licensed c .DoWhileStatement env' us suffix ys)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (small : Below ts.length) : ts = us := by
  obtain ⟨_,_,_,_,rfl,s,d,x⟩ := doParts p a
  obtain ⟨_,_,_,_,rfl,t,e,y⟩ := doParts q b
  simp only [List.cons_append,List.append_assoc] at eq
  obtain ⟨rfl,both⟩ := List.cons.inj eq
  obtain rfl := small x y both d e (by simp only [List.length_cons,List.length_append];omega)
  rw [s.unique t (List.append_cancel_left both)]

theorem labelledParts (p : Licensed c .LabelledStatement env ts rest xs) :
    ∃ t u body k, ts = t :: u :: body ∧ Arm c k body rest := by
  obtain ⟨_,m,h⟩ := layout rfl p
  have sup := p.children rfl
  change _ ∈ [[Atom.call .LabelIdentifier Holes.args,.word [58],.call .LabelledItem yAr]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | call _ id tail =>
    obtain ⟨t,rfl,_⟩ := Heads.labelIdentifier id
    obtain ⟨u,_,rfl,_,f⟩ := Holes.stripWord tail
    cases f with
    | call _ _ last =>
      cases last
      cases sup.tail.tail.head with
      | call _ item =>
        obtain ⟨_,mem,_,_,lic⟩ := Dispatch.child (names := names) (args := params) item rfl rfl
        exact ⟨t,u,_,_,by simp [Node.span],mem,_,_,lic⟩

theorem labelledUnique (p : Licensed c .LabelledStatement env ts rest xs)
    (q : Licensed c .LabelledStatement env' us suffix ys)
    (eq : ts ++ rest = us ++ suffix) (a : Boundary n rest) (b : Boundary n suffix)
    (fn : PrefixUnique .FunctionDeclaration) (small : Below ts.length) : ts = us := by
  obtain ⟨_,_,_,_,rfl,x⟩ := labelledParts p
  obtain ⟨_,_,_,_,rfl,y⟩ := labelledParts q
  simp only [List.cons_append,List.cons.injEq] at eq
  obtain ⟨rfl,rfl,both⟩ := eq
  rw [(x.unique y both a b fn small (by simp only [List.length_cons];omega)).1]

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Control
