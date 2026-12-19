module

public import Ecma262.Runtime.SourceAgreement.Localization.Paths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Sections
open Grammar Layouts Nesting Residual

private def command := Atom.call .Statement [.pass .Yield,.pass .Await,.pass .Return]
private def condition := [Atom.word [40],
  .call .Expression [.on .In,.pass .Yield,.pass .Await],.word [41]]
private def row := Holes.Framed [100,111] [59]
  (command :: .word [119,104,105,108,101] :: condition)

private theorem parts (h : Fits c env row xs)
    (zero : depth (xs.flatMap Node.span) = 0) :
    ∃ body word test, Fits c env condition test ∧ Enclosure.Whole (test.flatMap Node.span) ∧
      depth (test.flatMap Node.span) = 0 ∧
      ∃ start last, xs.flatMap Node.span =
        start :: ((body ++ [word]) ++ test.flatMap Node.span ++ [last]) ∧
        xs.map width = 1 :: body.length :: 1 :: (test.map width ++ [1]) := by
  unfold row Holes.Framed at h
  obtain ⟨first,_,rfl,start,h⟩ := Holes.stripWord h
  obtain ⟨_,last,rfl,finale,h⟩ := Holes.stripLast h
  unfold command at h
  cases h with
  | @call _ _ body _ _ _ _ syn lic more =>
    obtain ⟨word,test,rfl,keyword,h⟩ := Holes.stripWord more
    have b : depth body = 0 := (summary lic syn).balance
    refine ⟨body,word,test,h,Enclosure.whole h (n := 0) rfl,?_,first,last,
      by simp [Node.span],by simp [width,Node.span]⟩
    simp only [List.flatMap_cons,Node.span,List.flatMap_append,List.flatMap_nil,
      List.cons_append,List.nil_append,List.append_nil,add,b,cons,stamp,start,finale,keyword] at zero
    change 0 + (0 + (0 + (depth (test.flatMap Node.span) + (0 + 0)))) = 0 at zero
    simpa using zero

theorem doWhile (c : Config) (n m d : Nat) : Safe c n m d .DoWhileStatement := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have clauses : rows c .DoWhileStatement = [row] := rfl
  rw [clauses] at l r
  cases List.mem_singleton.mp l
  cases List.mem_singleton.mp r
  obtain ⟨_,_,_,i,whole,zero,_,_,left,a'⟩ := parts a (by rw [p.span];exact (summary p rfl).balance)
  obtain ⟨_,_,_,j,whole',zero',_,_,right,b'⟩ := parts b (by rw [q.span];exact (summary q rfl).balance)
  have eq := Holes.sameInside (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  have same := whole.tail whole' zero zero' eq
  rw [same] at eq
  have k := (List.append_inj' (List.append_cancel_right eq) rfl).1
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (by
    rw [a',b',k,Enclosure.widths i j (n := 0) rfl same]))

end Ecma262.Runtime.SourceAgreement.Localization.Sections
