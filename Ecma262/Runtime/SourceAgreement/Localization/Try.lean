module

public import Ecma262.Runtime.SourceAgreement.Localization.Do

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Sections
open Grammar Layouts Nesting Residual

def EndPart (ts : Stream) (head : Token) (body : Stream) :=
  ∃ pre, ts = (pre ++ [head]) ++ body ∧ Enclosure.Whole body ∧ depth body = 0

theorem EndPart.same (p : EndPart ts a x) (q : EndPart ts b y) : a = b ∧ x = y := by
  obtain ⟨_,l,i,h⟩ := p
  obtain ⟨_,r,j,k⟩ := q
  have eq := l.symm.trans r
  obtain rfl := i.tail j h k eq
  exact ⟨(List.cons.inj (List.append_inj' (List.append_cancel_right eq) rfl).2).1,rfl⟩

private def args := [Argument.pass .Yield,.pass .Await,.pass .Return]
private def catchWord := [99,97,116,99,104]
private def finalWord := [102,105,110,97,108,108,121]
private def block := Atom.call .Block args
private def final := Atom.call .Finally args
private def handler := Atom.call .Catch args
private def tryRows := [[handler],[final],[handler,final]]

private theorem catchPart (p : Licensed c .Catch env ts rest xs) :
    ∃ t body, EndPart ts t body ∧ t.text.map Fin.val ≠ finalWord := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word catchWord,.word [40],.call .CatchParameter Holes.args,.word [41],block],
    [.word catchWord,block]] at m
  rw [←p.span]
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨a,_,rfl,_,h⟩ := Holes.stripWord h
    obtain ⟨b,_,rfl,_,h⟩ := Holes.stripWord h
    cases h with
    | @call _ _ param _ _ _ _ _ _ tail =>
      obtain ⟨t,_,rfl,word,h⟩ := Holes.stripWord tail
      unfold block at h
      cases h with
      | call syn lic end' =>
        cases end'
        exact ⟨t,_,⟨a :: b :: param,by simp [Node.span],Enclosure.intact lic syn (n := 0) rfl,
          (summary lic syn).balance⟩,by rw [word];decide⟩
  · cases List.mem_singleton.mp m
    obtain ⟨t,_,rfl,word,h⟩ := Holes.stripWord h
    unfold block at h
    cases h with
    | call syn lic end' =>
      cases end'
      exact ⟨t,_,⟨[],by simp [Node.span],Enclosure.intact lic syn (n := 0) rfl,
        (summary lic syn).balance⟩,by rw [word];decide⟩

private theorem finalPart (p : Licensed c .Finally env ts rest xs) :
    ∃ t body, ts = t :: body ∧ t.text.map Fin.val = finalWord ∧
      Enclosure.Whole body ∧ depth body = 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word finalWord,block]] at m
  rw [←p.span]
  cases List.mem_singleton.mp m
  obtain ⟨t,_,rfl,word,h⟩ := Holes.stripWord h
  unfold block at h
  cases h with
  | call syn lic end' =>
    cases end'
    exact ⟨t,_,by simp [Node.span],word,Enclosure.intact lic syn (n := 0) rfl,
      (summary lic syn).balance⟩


private def encoding (ts : Stream) (t : Token) (body : Stream) : List Atom × List Nat :=
  if t.text.map Fin.val = finalWord then
    if ts.length = body.length + 1 then ([final],[ts.length])
    else ([handler,final],[ts.length - (body.length + 1),body.length + 1])
  else ([handler],[ts.length])

private theorem encode (p : Fits c env slots xs) (m : slots ∈ tryRows) :
    ∃ t body, EndPart (xs.flatMap Node.span) t body ∧
      (slots,xs.map width) = encoding (xs.flatMap Node.span) t body := by
  simp only [tryRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · unfold handler at p
    cases p with
    | call _ lic more =>
      cases more
      obtain ⟨t,b,e,h⟩ := catchPart lic
      exact ⟨t,b,by simpa [Node.span] using e,by simp [encoding,h,handler,width,Node.span]⟩
  · unfold final at p
    cases p with
    | call _ lic more =>
      cases more
      obtain ⟨t,b,rfl,h,w,k⟩ := finalPart lic
      exact ⟨t,b,⟨[],by simp [Node.span],w,k⟩,by simp [encoding,h,final,width,Node.span]⟩
  · unfold handler final at p
    cases p with
    | @call _ _ first _ _ _ _ _ lic more =>
      have nonempty : first ≠ [] := by
        rintro rfl
        have bad := nullable lic
        contradiction
      cases more with
      | call _ fin end' =>
        cases end'
        obtain ⟨t,b,rfl,h,w,k⟩ := finalPart fin
        exact ⟨t,b,⟨first,by simp [Node.span],w,k⟩,by
          simp [encoding,h,nonempty,final,handler,width,Node.span]⟩


private def start := Atom.word [116,114,121]
private def tried := tryRows.map fun body => start :: block :: body

private theorem strip (p : Fits c env slots xs) (m : slots ∈ tried) :
    ∃ pre body ys, body ∈ tryRows ∧ Fits c env body ys ∧
      Enclosure.Whole pre ∧ depth pre = 0 ∧
      ∃ t, xs.flatMap Node.span = t :: (pre ++ ys.flatMap Node.span) ∧
        slots = start :: block :: body ∧ xs.map width = 1 :: pre.length :: ys.map width := by
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
  unfold start block at p
  obtain ⟨t,_,rfl,_,h⟩ := Holes.stripWord p
  cases h with
  | call s lic rest =>
    exact ⟨_,_,_,mem,rest,Enclosure.intact lic s (n := 0) rfl,(summary lic s).balance,
      t,rfl,rfl,rfl⟩

theorem tryStatement (c : Config) (n m d : Nat) : Safe c n m d .TryStatement := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  change _ ∈ tried at l r
  obtain ⟨_,_,_,u,i,h,zero,_,left,rfl,a'⟩ := strip a l
  obtain ⟨_,_,_,v,j,k,zero',_,right,rfl,b'⟩ := strip b r
  have eq := (List.cons.inj (left.symm.trans (p.span.trans (q.span.symm.trans right)))).2
  obtain rfl := h.unique k zero zero' eq
  have same := List.append_cancel_left eq
  obtain ⟨_,_,ha,e⟩ := encode i u
  obtain ⟨_,_,hb,f⟩ := encode j v
  rw [same] at ha e
  obtain ⟨rfl,rfl⟩ := ha.same hb
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (e.trans f.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (by rw [a',b',sizes]))

end Ecma262.Runtime.SourceAgreement.Localization.Sections
