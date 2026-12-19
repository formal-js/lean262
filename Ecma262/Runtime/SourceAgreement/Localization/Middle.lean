module

public import Ecma262.Runtime.SourceAgreement.Localization.Joints

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Counter
open Grammar Layouts Nesting Residual SourceRejection SourceCode

private def lastRow := [Atom.token .TemplateMiddle [],
  .call .Expression [.on .In,.pass .Yield,.pass .Await]]

private def moreRow := Atom.call .TemplateMiddleList Holes.args :: lastRow

private def code (pre body : Stream) : List Atom × List Nat :=
  if pre.isEmpty then (lastRow,[1,body.length])
  else (moreRow,[pre.length,1,body.length])

private theorem kind (p : Produced c (.token .TemplateMiddle t xs) rest) :
    Continuation t ∧ (stamp t).1 = 0 := by
  cases p with
  | token cat d =>
    exact ⟨.inl (List.mem_singleton.mp (Categories.member cat d)),
      by rw [stamp,lexical_sound rfl d];rfl⟩

private theorem leaf (p : Fits c env lastRow xs) (supplied : Supplied c xs rest) :
    ∃ t body, Continuation t ∧ (stamp t).1 = 0 ∧ walk 0 0 body = some 0 ∧
      xs.flatMap Node.span = t :: body ∧ xs.map width = [1,body.length] := by
  unfold lastRow at p
  cases p with
  | @token _ _ _ _ t _ next =>
    cases next with
    | call syn lic next =>
      cases next
      obtain ⟨h,e⟩ := kind supplied.head
      exact ⟨t,_,h,e,complete rfl syn lic,by simp [Node.span],rfl⟩

private structure Last (pre : Stream) (t : Token) (body : Stream) : Prop where
  zero : depth pre = 0
  mid : Continuation t
  change : (stamp t).1 = 0
  inside : walk 0 0 body = some 0

private theorem Last.shorter (p : Last a t xs) (q : Last b u ys)
    (k : b = a ++ extra) (eq : t :: xs = extra ++ u :: ys) : extra = [] := by
  cases extra with
  | nil => rfl
  | cons v tail =>
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    have zero := q.zero
    rw [k,add,p.zero,cons,p.change] at zero
    have inside := p.inside
    change xs = tail ++ u :: ys at e
    rw [e,append] at inside
    have d : depth tail = 0 := by omega
    rw [d,Int.zero_add] at inside
    cases h : walk 0 0 tail with
    | none => rw [h] at inside;contradiction
    | some n =>
      rw [h,Option.bind_some,walk,q.mid.stop n] at inside
      contradiction

private theorem Last.equal (p : Last a t xs) (q : Last b u ys)
    (eq : a ++ t :: xs = b ++ u :: ys) : a = b ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,h,e⟩|⟨extra,h,e⟩
  · obtain rfl := p.shorter q h e
    simp at h e;exact ⟨h.symm,e.2⟩
  · obtain rfl := q.shorter p h e
    simp at h e;exact ⟨h,e.2.symm⟩

private theorem partsOf (p : Fits c env slots xs) (supplied : Supplied c xs rest)
    (m : slots ∈ rows c .TemplateMiddleList) :
    ∃ pre t body, Last pre t body ∧ xs.flatMap Node.span = pre ++ t :: body ∧
      (slots,xs.map width) = code pre body := by
  change slots ∈ [lastRow,moreRow] at m
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨t,b,h,e,k,l,w⟩ := leaf p supplied
    exact ⟨[],_,_,⟨rfl,h,e,k⟩,l,by rw [w];rfl⟩
  cases List.mem_singleton.mp m
  unfold moreRow at p
  cases p with
  | @call _ _ pre _ _ _ _ syn lic more =>
    obtain ⟨t,b,h,e,k,l,w⟩ := leaf more supplied.tail
    have nonempty : pre ≠ [] := by
      intro eq
      subst pre
      have bad := nullable lic
      contradiction
    exact ⟨_,_,_,⟨(summary lic syn).balance,h,e,k⟩,by rw [List.flatMap_cons,Node.span,l],
      by simp [code,nonempty,w,moreRow,width,Node.span]⟩

theorem middleList (c : Config) (n m d : Nat) : Safe c n m d .TemplateMiddleList := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,_,_,i,left,u⟩ := partsOf a (p.children rfl) l
  obtain ⟨_,_,_,j,right,v⟩ := partsOf b (q.children rfl) r
  obtain ⟨rfl,rfl⟩ := i.equal j (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  obtain ⟨rfl,same⟩ := Prod.mk.inj (u.trans v.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 same)

def selected : NT → Bool
  | .ConditionalExpression | .SubstitutionTemplate | .TemplateMiddleList => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact conditional _ _ _ _
  · exact substitution _ _ _ _
  · exact middleList _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Reachable.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Reachable.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Counter
