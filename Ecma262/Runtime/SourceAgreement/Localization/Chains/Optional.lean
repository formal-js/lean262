module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Delimiters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Residual

/-- A chain is represented in reverse order. Its final list element
corresponds to the unique initial optional punctuator. -/
inductive Fragment : Stream → List Step → Prop
  | start : Trailer ts s → s.starts = true → Fragment ts [s]
  | more : Fragment pre ss → Trailer ts s → s.starts = false →
      Fragment (pre ++ ts) (s :: ss)

def used : List Step → Nat
  | [] => 0
  | s :: ss => used ss + s.width

theorem Fragment.size (p : Fragment ts ss) : ts.length = used ss := by
  induction p with
  | start h => simp [used,h.size]
  | more _ h _ ih => rw [List.length_append,ih,h.size,used]

theorem Fragment.ends (p : Fragment ts ss) : NotOptional ts := by
  cases p with
  | start h => exact h.noEnd []
  | more _ h => exact h.noEnd _

theorem Fragment.unique (p : Fragment ts ss) (q : Fragment us rs)
    (eq : ts = us) : ss = rs := by
  have none : NotOptional [] := by simp [NotOptional]
  induction p generalizing us rs with
  | start a yes =>
    cases q with
    | start b =>
      cases (a.unique b none none eq).2
      rfl
    | more earlier b no =>
      cases (a.unique b none earlier.ends eq).2
      exact Bool.noConfusion (yes.symm.trans no)
  | more prior a no ih =>
    cases q with
    | start b yes =>
      cases (a.unique b prior.ends none eq).2
      exact Bool.noConfusion (yes.symm.trans no)
    | more earlier b =>
      obtain ⟨same,rfl⟩ := a.unique b prior.ends earlier.ends eq
      cases ih earlier same
      rfl

def Frame.extend (f : Frame) (tail : List Step) := {f with steps := tail ++ f.steps}

theorem Fragment.extend (p : Fragment ts ss) (h : Trace xs f) (ready : f.ready) :
    Trace (xs ++ ts) (f.extend ss) := by
  induction p with
  | start a => exact h.add a (.inl ready)
  | @more _ pieces _ _ prior a _ ih =>
    have ne : f.extend pieces |>.ready := by
      cases prior <;> exact .inr (List.cons_ne_nil _ _)
    rw [←List.append_assoc]
    exact ih.add a (.inl ne)

def variants : List Form := [.arguments,.index,.name,.template,.privateName]
def optChain := Atom.call .OptionalChain Holes.args

private def shape : List Step → List Atom × List Nat
  | [] => ([],[])
  | s :: ss =>
    if s.starts then (s.symbols,s.sizes)
    else (optChain :: s.symbols,used ss :: s.sizes)

private def projected :=
  variants.map (segment true) ++ variants.map (fun f => optChain :: segment false f)

private theorem parseFragment (m : slots ∈ projected) (p : Fits c env slots xs)
    (h : Supplied c xs rest) :
    ∃ ss, Fragment (xs.flatMap Node.span) ss ∧ (slots,xs.map width) = shape ss := by
  rcases List.mem_append.mp m with head|more
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp head
    obtain ⟨s,e,k,u,l⟩ := decode p h
    exact ⟨_,.start u e,by simp [shape,Step.symbols,e,k,l]⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp more
    unfold optChain at p
    cases p with
    | call syn lic extra =>
      obtain ⟨_,mem,inner⟩ := layout syn lic
      obtain ⟨ss,prior,_⟩ := parseFragment mem inner (lic.children syn)
      rw [lic.span] at prior
      obtain ⟨s,e,k,u,l⟩ := decode extra h.tail
      exact ⟨_,.more prior u e,by simp [shape,Step.symbols,e,k,l,width,Node.span,prior.size,optChain]⟩
termination_by sizeOf xs
decreasing_by subst xs;simp;omega

theorem fragment (p : Licensed c .OptionalChain env ts rest xs) :
    ∃ ss, Fragment ts ss := by
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨_,k,_⟩ := parseFragment m h (p.children rfl)
  rw [p.span] at k
  exact ⟨_,k⟩

theorem optionalChain (c : Config) (n m d : Nat) : Safe c n m d .OptionalChain := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,i,h⟩ := parseFragment l a (p.children rfl)
  obtain ⟨_,j,k⟩ := parseFragment r b (q.children rfl)
  cases i.unique j (p.span.trans q.span.symm)
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (h.trans k.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 sizes)

end Ecma262.Runtime.SourceAgreement.Localization.Chains
