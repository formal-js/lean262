module

public import Ecma262.Runtime.SourceAgreement.Localization.Conditional

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Counter
open Grammar Layouts Nesting Residual

def Continuation (t : Token) :=
  label t = .templateMiddle ∨ label t = .templateTail

theorem Continuation.stop (h : Continuation t) (k : Nat) : step 0 k (label t) = none := by
  rcases h with e|e <;> rw [e] <;> rfl

private def begins : List Atom → Bool
  | .call nt _ :: _ => nt == .TemplateMiddleList
  | .token nt args :: _ => (nt == .TemplateMiddle || nt == .TemplateTail) && args.isEmpty
  | _ => false

private theorem spanRule (m : r ∈ productions c .TemplateSpans) : begins r.rhs = true :=
  List.all_eq_true.mp
    (show (productions c .TemplateSpans).all (fun r => begins r.rhs) = true from rfl) _ m

private theorem midRule (m : r ∈ productions c .TemplateMiddleList) : begins r.rhs = true :=
  List.all_eq_true.mp
    (show (productions c .TemplateMiddleList).all (fun r => begins r.rhs) = true from rfl) _ m

private theorem first (d : Derivation c (productions c) env body ts rest)
    (ok : begins body = true) : ∃ t tail, d.forest.flatMap Node.span = t :: tail ∧ Continuation t := by
  induction d with
  | @token _ nt args _ _ _ t sub _ _ _ =>
    refine ⟨t,_,rfl,?_⟩
    have allowed : (nt = .TemplateMiddle ∨ nt = .TemplateTail) ∧ args = [] := by
      simpa [begins] using ok
    obtain ⟨h,rfl⟩ := allowed
    obtain ⟨p⟩ := Ecma262.Runtime.SourceAgreement.Localization.Spread.token sub
    rcases h with rfl|rfl
    · exact .inl (List.mem_singleton.mp (Categories.member (by simp [TokenCategory]) p))
    · exact .inr (List.mem_singleton.mp (Categories.member (by simp [TokenCategory]) p))
  | @call nt _ _ _ _ _ _ _ mem _ sub _ _ ih _ =>
    have eq : nt = .TemplateMiddleList := beq_iff_eq.mp ok
    subst nt
    obtain ⟨_,_,e,k⟩ := ih (midRule mem)
    rw [List.append_cancel_right sub.forest_span] at e
    rw [Derivation.forest,List.flatMap_cons,Node.span,e]
    exact ⟨_,_,rfl,k⟩
  | _ => contradiction

private theorem starts (p : Licensed c .TemplateSpans env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ Break t := by
  obtain ⟨_,m,_,_,d,rfl⟩ := p
  obtain ⟨_,_,e,h⟩ := first d (spanRule m)
  rw [List.append_cancel_right d.forest_span] at e
  exact ⟨_,_,e,h.stop 0⟩

private def expression := Atom.call .Expression [.on .In,.pass .Yield,.pass .Await]
private def body := [Atom.token .TemplateHead [],expression,.call .TemplateSpans Holes.args]

private theorem part (h : Fits c env body xs) :
    ∃ head x t y, depth x = 0 ∧ walk 0 0 x = some 0 ∧ Break t ∧
      xs.flatMap Node.span = head :: (x ++ t :: y) ∧ xs.map width = [1,x.length,y.length+1] := by
  unfold body expression at h
  cases h with
  | @token _ _ _ _ head _ p =>
    cases p with
    | call syn lic more =>
      cases more with
      | call _ spans next =>
        cases next
        obtain ⟨_,_,rfl,yes⟩ := starts spans
        exact ⟨head,_,_,_,(summary lic syn).balance,complete rfl syn lic,yes,
          by simp [Node.span],rfl⟩

theorem substitution (c : Config) (n m d : Nat) : Safe c n m d .SubstitutionTemplate := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have forms : rows c .SubstitutionTemplate = [body] := rfl
  rw [forms,List.mem_singleton] at l r
  subst_vars
  obtain ⟨_,_,_,_,k,x,t,left,first⟩ := part a
  obtain ⟨_,_,_,_,j,y,u,right,second⟩ := part b
  have eq := (List.cons.inj (left.symm.trans (p.span.trans (q.span.symm.trans right)))).2
  obtain ⟨rfl,rfl,rfl⟩ := cut k j x y t u eq
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (first.trans second.symm))

end Ecma262.Runtime.SourceAgreement.Localization.Counter
