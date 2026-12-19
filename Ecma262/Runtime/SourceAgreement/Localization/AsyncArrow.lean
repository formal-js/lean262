module

public import Ecma262.Runtime.SourceAgreement.Localization.Tail

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Paths
open Grammar Layouts Nesting Residual

private def asyncWord : List Nat := [97,115,121,110,99]
private def concise := Atom.call .AsyncConciseBody [.pass .In]
private def single := [Atom.word asyncWord,.call .AsyncArrowBindingIdentifier [.pass .Yield],
  .word [61,62],concise]
private def cover := [Atom.call .CoverCallExpressionAndAsyncArrowHead Holes.args,
  .word [61,62],concise]

private def code (pre post : Stream) : List Atom × List Nat :=
  if pre.length = 2 then (single,[1,1,1,post.length])
  else (cover,[pre.length,1,post.length])

private theorem length (p : Licensed c .CoverCallExpressionAndAsyncArrowHead env ts rest xs) :
    3 ≤ ts.length := by
  obtain ⟨row,m,h⟩ := layout rfl p
  change row ∈ [[.call .MemberExpression Holes.args,.call .Arguments Holes.args]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | @call _ _ part _ _ _ _ _ lex more =>
    have ne : part ≠ [] := fun e => by
      subst part
      have bad := nullable lex
      contradiction
    have pos := List.length_pos_iff.mpr ne
    cases more with
    | @call _ _ suffix _ _ _ _ syn args next =>
      cases next
      obtain ⟨_,mem,p⟩ := layout syn args
      have bound := of_decide_eq_true (List.all_eq_true.mp
        (show (rows c .Arguments).all (fun row => decide (2 ≤ minimum row)) = true from rfl) _ mem)
      have len := Nat.le_trans bound p.lower
      rw [args.span] at len
      simp only [List.flatMap_cons,Node.span,List.length_append,List.flatMap_nil,List.length_nil]
      omega

private theorem prepend (eq : t.text.map Fin.val = asyncWord) (h : Hidden 3 ts) :
    Hidden 3 (t :: ts) := by
  intro pre u post e zero level
  have rank : stamp t = (0,14) := by rw [stamp,eq];rfl
  cases pre with
  | nil =>
    cases e
    rw [rank] at level
    contradiction
  | cons v pre =>
    obtain ⟨rfl,same⟩ := List.cons.inj e
    rw [cons,rank] at zero
    exact h pre u post same (by simp at zero;exact zero) level

private theorem splitArrow (h : Fits c env slots xs)
    (m : slots ∈ rows c .AsyncArrowFunction) :
    ∃ pre t post, Marker false 3 pre t post ∧ xs.flatMap Node.span = pre ++ t :: post ∧
      (slots,xs.map width) = code pre post := by
  change slots ∈ [single,cover] at m
  rcases List.mem_cons.mp m with rfl|k
  · unfold single concise at h
    obtain ⟨t,_,rfl,e,a⟩ := Holes.stripWord h
    cases a with
    | @call _ _ part _ _ _ _ syn p next =>
      obtain ⟨u,_,rfl,arrow,b⟩ := Holes.stripWord next
      cases b with
      | @call _ _ rest _ _ _ _ _ _ endRow =>
        cases endRow
        have rank : stamp u = (0,3) := by rw [stamp,arrow];rfl
        have zero : depth (t :: part) = 0 := by
          rw [cons,stamp,e,(summary p syn).balance];rfl
        have len := p.width_one rfl
        exact ⟨_,u,rest,⟨zero,by rw [rank],by rw [rank],
          prepend e ((summary p syn).hidden (by decide))⟩,
          by simp [Node.span],by simp [single,code,width,Node.span,len]⟩
  · cases List.mem_singleton.mp k
    unfold cover concise at h
    cases h with
    | @call _ _ part _ _ _ _ syn p next =>
      obtain ⟨u,_,rfl,arrow,b⟩ := Holes.stripWord next
      cases b with
      | @call _ _ rest _ _ _ _ _ _ endRow =>
        cases endRow
        have rank : stamp u = (0,3) := by rw [stamp,arrow];rfl
        have len := length p
        have ne : part.length ≠ 2 := by omega
        exact ⟨_,u,rest,⟨(summary p syn).balance,by rw [rank],by rw [rank],
          (summary p syn).hidden (by decide)⟩,
          by simp [Node.span],by simp [cover,code,width,Node.span,ne]⟩

theorem asyncArrow (c : Config) (n m d : Nat) : Safe c n m d .AsyncArrowFunction := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,_,_,x,left,i⟩ := splitArrow a l
  obtain ⟨_,_,_,y,right,j⟩ := splitArrow b r
  obtain ⟨rfl,rfl,rfl⟩ := x.same y (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  obtain ⟨rfl,same⟩ := Prod.mk.inj (i.trans j.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 same)

end Ecma262.Runtime.SourceAgreement.Localization.Paths
