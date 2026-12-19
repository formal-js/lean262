module

public import Ecma262.Runtime.SourceAgreement.Localization.Patterns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread.Cover
open Grammar Layouts Nesting Comma Residual Holes

private def expression := Atom.call .Expression [.on .In,.pass .Yield,.pass .Await]
private def ident := Atom.call .BindingIdentifier Holes.args
private def pattern := Atom.call .BindingPattern Holes.args
private def choices : List (List Atom) := [[],[.word dots,ident],[.word dots,pattern]]
private def casesFor : List (List Atom) :=
  [[],[expression],[expression,.word [44]],[.word dots,ident],[.word dots,pattern],
   [expression,.word [44],.word dots,ident],[expression,.word [44],.word dots,pattern]]

private theorem generated (c : Config) : rows c .CoverParenthesizedExpressionAndArrowParameterList =
    casesFor.map (Framed [40] [41]) := rfl

private theorem regularExpression (p : Licensed c .Expression env ts rest xs) : Regular ts := by
  obtain ⟨row,m,h⟩ := layout rfl p
  let args := [Argument.pass .In,.pass .Yield,.pass .Await]
  change row ∈ [[.call .AssignmentExpression args],
    [.call .Expression args,.word [44],.call .AssignmentExpression args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←p.span]
  rcases m with rfl|rfl
  · cases h with
    | call s sub next =>
      cases next
      have ne := Holes.nonempty s sub rfl
      exact ⟨[],[],_,⟨rfl,.inr ne,(summary sub s).hidden (by decide),
        .inl ⟨rfl,by simp [Node.span]⟩⟩,ne.1,assignment_plain sub⟩
  · cases h with
    | call s left more =>
      obtain ⟨_,_,rfl,eq,k⟩ := stripWord more
      cases k with
      | call u right next =>
        cases next
        have ne := Holes.nonempty u right rfl
        exact ⟨_,[],_,⟨rfl,.inr ne,(summary right u).hidden (by decide),
          .inr ⟨Holes.listed s left rfl rfl,_,beq_iff_eq.mpr eq,by simp [Node.span]⟩⟩,
          ne.1,assignment_plain right⟩

private theorem wide (p : Licensed c .BindingPattern env ts rest xs) : 2 ≤ ts.length := by
  have root {nt env ts rest xs} (syn : LexicalAudit.syntactic nt)
      (lic : Licensed c nt env ts rest xs)
      (small : (rows c nt).all (fun row => decide (2 ≤ minimum row)) = true) : 2 ≤ ts.length := by
    obtain ⟨_,m,h⟩ := layout syn lic
    rw [←lic.span]
    exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp small _ m)) h.lower
  obtain ⟨row,m,h⟩ := layout rfl p
  change row ∈ [[.call .ObjectBindingPattern Holes.args],[.call .ArrayBindingPattern Holes.args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [←p.span]
  rcases m with rfl|rfl <;>
    cases h with
    | call s sub next =>
      cases next
      simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using root s sub rfl

private def ending (n : Nat) : List Atom × List Nat :=
  if n = 0 then ([],[])
  else ([.word dots,if n = 2 then ident else pattern],[1,n-1])

private def code (pre tail : Stream) : List Atom × List Nat :=
  let k := ending tail.length
  if pre.isEmpty then k else
    (expression :: .word [44] :: k.1,pre.length :: 1 :: k.2)

private def Last (ts : Stream) :=
  (ts = [] ∨ Holes.Nonempty ts) ∧ Hidden 1 ts ∧ (ts = [] ∨ withDots ts = true)

private theorem afterDots (eq : t.text.map Fin.val = dots) (h : Hidden 1 ts) :
    Last (t :: ts) := by
  refine ⟨.inr ⟨List.cons_ne_nil _ _,?_⟩,dots_hidden h eq,.inr (beq_iff_eq.mpr eq)⟩
  intro u tail e k
  cases e
  have bad := (beq_iff_eq.mp k).symm.trans eq
  contradiction

private theorem last (p : Fits c env slots xs) (m : slots ∈ choices) :
    Last (xs.flatMap Node.span) ∧
      (slots,xs.map width) = ending (xs.flatMap Node.span).length := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases p
    exact ⟨⟨.inl rfl,by intro pre t post e;simp at e,.inl rfl⟩,rfl⟩
  · obtain ⟨_,_,rfl,eq,k⟩ := stripWord p
    unfold ident at k
    cases k with
    | call syn sub next =>
      cases next
      have unit := sub.width_one rfl
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.singleton_append]
      exact ⟨afterDots eq ((summary sub syn).hidden (by decide)),by simp [width,Node.span,unit,ending,ident]⟩
  · obtain ⟨_,_,rfl,eq,k⟩ := stripWord p
    unfold pattern at k
    cases k with
    | @call _ _ part _ _ _ _ syn sub next =>
      cases next
      have len := wide sub
      have neq : part.length ≠ 1 := by omega
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.singleton_append]
      exact ⟨afterDots eq ((summary sub syn).hidden (by decide)),
        by simp [width,Node.span,ending,pattern,neq]⟩


private def Form (slots : List Atom) (xs : List Node) :=
  (Regular (xs.flatMap Node.span) ∧ slots = [expression] ∧
    xs.map width = [(xs.flatMap Node.span).length]) ∨
  ∃ pre item, Segment (xs.flatMap Node.span) pre [] item ∧
    (item = [] ∨ withDots item = true) ∧ (slots,xs.map width) = code pre item

private theorem decode (mem : slots ∈ casesFor) (p : Fits c env slots xs) :
    Form slots xs := by
  have cases' : slots = [expression] ∨ slots ∈ choices ∨
      ∃ row ∈ choices, slots = expression :: .word [44] :: row := by
    simp only [casesFor,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl (.head _))
    · exact .inl rfl
    · exact .inr (.inr ⟨_,.head _,rfl⟩)
    · exact .inr (.inl (.tail _ (.head _)))
    · exact .inr (.inl (.tail _ (.tail _ (.head _))))
    · exact .inr (.inr ⟨_,.tail _ (.head _),rfl⟩)
    · exact .inr (.inr ⟨_,.tail _ (.tail _ (.head _)),rfl⟩)
  rcases cases' with rfl|m|⟨_,m,rfl⟩
  · unfold expression at p
    cases p with
    | call _ sub more =>
      cases more
      exact .inl ⟨by simpa [Node.span] using regularExpression sub,rfl,by simp [width,Node.span]⟩
  · obtain ⟨⟨ne,hidden,flag⟩,e⟩ := last p m
    exact .inr ⟨[],_,⟨rfl,ne,hidden,.inl ⟨rfl,rfl⟩⟩,flag,e⟩
  · unfold expression at p
    cases p with
    | call syn left more =>
      obtain ⟨_,_,rfl,comma,k⟩ := stripWord more
      have prefixOk := Holes.listed syn left rfl rfl
      obtain ⟨⟨ne,hidden,flag⟩,eq⟩ := last k m
      exact .inr ⟨_,_,⟨rfl,ne,hidden,.inr ⟨prefixOk,_,beq_iff_eq.mpr comma,rfl⟩⟩,
        flag,by simp only [code,←eq,List.isEmpty_iff,prefixOk.present,ite_false];rfl⟩

private theorem Form.unique (a : Form x xs) (b : Form y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) :
    x = y ∧ xs.map width = ys.map width := by
  rcases a with ⟨p,rfl,l⟩|⟨_,_,s,u,h⟩ <;> rcases b with ⟨q,rfl,r⟩|⟨_,_,t,v,k⟩
  · exact ⟨rfl,by rw [l,r,eq]⟩
  · rw [eq] at p
    exact (p.excludes t v).elim
  · rw [eq] at s
    exact (q.excludes s u).elim
  · rw [eq] at s
    obtain ⟨rfl,_,rfl⟩ := s.unique t
    exact Prod.mk.inj (h.trans k.symm)

theorem parenthesized (c : Config) (n m d : Nat) :
    Safe c n m d .CoverParenthesizedExpressionAndArrowParameterList := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,a,_,b,x,y,bad⟩ := bad
  rw [generated] at a b
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp b
  obtain ⟨_,_,_,left,sizes,h⟩ := trim x
  obtain ⟨_,_,_,right,widths,k⟩ := trim y
  have eq := sameInside (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  obtain ⟨rfl,same⟩ := (decode u h).unique (decode v k) eq
  rw [same] at sizes
  exact bad.elim (fun b => b.1 rfl) (fun b => b.2.2 (sizes.trans widths.symm))

end Ecma262.Runtime.SourceAgreement.Localization.Spread.Cover

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Residual SourceCode SourceRejection

def casesLeft (c : Config) (n m d : Nat) :=
  (Spread.filtered c n m d).filter fun nt =>
    !(nt == .CoverParenthesizedExpressionAndArrowParameterList)

theorem narrowed (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (casesLeft (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Spread.disagreement h
  refine ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ ?_⟩
  intro nt h
  cases beq_iff_eq.mp h
  exact Cover.parenthesized _ _ _ _

end Ecma262.Runtime.SourceAgreement.Localization.Spread
