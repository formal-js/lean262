module

public import Ecma262.Runtime.SourceAgreement.Localization.Trim

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar Layouts Comma Residual

private def bodies : List (List Atom) :=
  [[],[.call .Elision []],[.call .ElementList args],
   [.call .ElementList args,.word [44]],
   [.call .ElementList args,.word [44],.call .Elision []]]

private theorem generated (c : Config) :
    rows c .ArrayLiteral = bodies.map (Framed [91] [93]) := rfl

private def code (len count : Nat) : List Atom × List Nat :=
  if len = 0 then
    if count = 0 then ([],[]) else ([.call .Elision []],[count])
  else if count = 0 then ([.call .ElementList args],[len])
  else if count = 1 then ([.call .ElementList args,.word [44]],[len,1])
  else ([.call .ElementList args,.word [44],.call .Elision []],[len,1,count-1])

private def View (body : List Atom) (xs : List Node) :=
  ∃ pre tail : Stream, (pre = [] ∨ Listed pre) ∧ Only tail ∧
    xs.flatMap Node.span = pre ++ tail ∧ (body,xs.map width) = code pre.length tail.length

private theorem decode (mem : body ∈ bodies) (h : Fits c env body xs) : View body xs := by
  simp only [bodies,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · cases h;exact ⟨[],[],.inl rfl,rfl,rfl,rfl⟩
  · cases h with
    | call _ p more =>
      cases more
      obtain ⟨all,ne⟩ := elision p
      exact ⟨[],_,.inl rfl,all,by simp [Node.span],by simp [width,Node.span,code,ne]⟩
  · cases h with
    | call syn p more =>
      cases more
      have ok := listed syn p rfl rfl
      exact ⟨_,[],.inr ok,rfl,rfl,by simp [width,Node.span,code,ok.present]⟩
  · cases h with
    | call syn p more =>
      obtain ⟨t,_,rfl,eq,next⟩ := stripWord more
      cases next
      have ok := listed syn p rfl rfl
      have only : Only [t] := Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr eq,rfl⟩
      exact ⟨_,_,.inr ok,only,rfl,by simp [width,Node.span,code,ok.present]⟩
  · cases h with
    | call syn p more =>
      obtain ⟨t,_,rfl,eq,next⟩ := stripWord more
      cases next with
      | @call _ _ tail _ _ _ _ _ q end' =>
        cases end'
        have ok := listed syn p rfl rfl
        obtain ⟨all,ne⟩ := elision q
        have only : Only (t :: tail) := Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr eq,all⟩
        exact ⟨_,_,.inr ok,only,by simp [Node.span],by simp [width,Node.span,code,ok.present,ne]⟩

theorem arrayLiteral (c : Config) (n m d : Nat) : Safe c n m d .ArrayLiteral := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  rw [generated] at l r
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp l
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp r
  obtain ⟨_,_,_,left,sizes,a'⟩ := trim a
  obtain ⟨_,_,_,right,widths,b'⟩ := trim b
  obtain ⟨_,_,pre,tail,first,i⟩ := decode u a'
  obtain ⟨_,_,pre',tail',second,j⟩ := decode v b'
  have eq := sameInside (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  obtain ⟨rfl,rfl⟩ := trailing pre pre' tail tail' (first.symm.trans (eq.trans second))
  obtain ⟨rfl,same⟩ := Prod.mk.inj (i.trans j.symm)
  rw [same] at sizes
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (sizes.trans widths.symm))

end Ecma262.Runtime.SourceAgreement.Localization.Holes
