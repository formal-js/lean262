module

public import Ecma262.Runtime.SourceAgreement.Localization.Middle

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Paths
open Grammar Layouts Nesting Residual

private def heritage := Atom.call .ClassHeritage Holes.args
private def body := Atom.call .ClassBody Holes.args
private def classes : List (List Atom) :=
  [[.word [123],.word [125]],[.word [123],body,.word [125]]]
private def tails := classes ++ classes.map (heritage :: ·)

private def code (pre last : Stream) : List Atom × List Nat :=
  let pair := if last.length = 2 then ([Atom.word [123],.word [125]],[1,1])
    else ([.word [123],body,.word [125]],[1,last.length - 2,1])
  if pre.isEmpty then pair else (heritage :: pair.1,pre.length :: pair.2)

private theorem closed (h : Fits c env slots xs) (m : slots ∈ classes) :
    Enclosure.Whole (xs.flatMap Node.span) ∧
    (slots,xs.map width) = code [] (xs.flatMap Node.span) := by
  have ok : Enclosure.isolated c 0 slots = true :=
    List.all_eq_true.mp (show classes.all (Enclosure.isolated c 0) = true from rfl) _ m
  refine ⟨Enclosure.whole h ok,?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨_,_,rfl,_,a⟩ := Holes.stripWord h
    obtain ⟨_,_,rfl,_,b⟩ := Holes.stripWord a
    cases b
    rfl
  · cases List.mem_singleton.mp m
    obtain ⟨_,_,rfl,_,a⟩ := Holes.stripWord h
    unfold body at a
    cases a with
    | @call _ _ ts _ _ _ _ _ lic more =>
      obtain ⟨_,_,rfl,_,b⟩ := Holes.stripWord more
      cases b
      have len : ts.length ≠ 0 := by
        intro e
        obtain rfl := List.length_eq_zero_iff.mp e
        have bad := nullable lic
        contradiction
      simp [code,body,width,Node.span,len]

private theorem part (h : Fits c env slots xs) (m : slots ∈ tails) :
    ∃ pre last, depth pre = 0 ∧ Enclosure.Whole last ∧ xs.flatMap Node.span = pre ++ last ∧
      (slots,xs.map width) = code pre last := by
  rcases List.mem_append.mp m with k|k
  · obtain ⟨p,e⟩ := closed h k
    exact ⟨[],_,rfl,p,rfl,e⟩
  · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp k
    unfold heritage at h
    cases h with
    | @call _ _ ts _ _ _ _ syn lic more =>
      have ne : ts ≠ [] := by
        rintro rfl
        have bad := nullable lic
        contradiction
      obtain ⟨p,e⟩ := closed more mem
      refine ⟨_,_,(summary lic syn).balance,p,rfl,?_⟩
      have carry := congrArg
        (fun q : List Atom × List Nat => (heritage :: q.1,ts.length :: q.2)) e
      simpa only [List.map_cons,width,Node.span,code,List.isEmpty_iff,ne,ite_false,List.isEmpty_nil,ite_true] using carry

theorem classTail (c : Config) (n m d : Nat) : Safe c n m d .ClassTail := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have forms : rows c .ClassTail = tails := rfl
  rw [forms] at l r
  obtain ⟨_,last,zero,x,left,widths⟩ := part a l
  obtain ⟨_,last',zero',y,right,widths'⟩ := part b r
  have eq := left.symm.trans (p.span.trans (q.span.symm.trans right))
  have balanced : depth last = 0 := by
    have ok := (summary p rfl).balance
    rw [←p.span,left,add,zero,Int.zero_add] at ok
    exact ok
  have balanced' : depth last' = 0 := by
    have ok := (summary q rfl).balance
    rw [←q.span,right,add,zero',Int.zero_add] at ok
    exact ok
  obtain rfl := x.tail y balanced balanced' eq
  cases List.append_cancel_right eq
  obtain ⟨rfl,same⟩ := Prod.mk.inj (widths.trans widths'.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 same)

end Ecma262.Runtime.SourceAgreement.Localization.Paths
