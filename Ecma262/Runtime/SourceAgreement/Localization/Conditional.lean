module

public import Ecma262.Runtime.SourceAgreement.Localization.Surface

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Counter
open Grammar Layouts Nesting Residual

def Break (t : Token) := step 0 0 (label t) = none

private theorem shorter (a : depth xs = 0) (p : walk 0 0 xs = some 0) (b : walk 0 0 ys = some 0)
    (stop : Break t) (eq : ys = xs ++ extra) (more : t :: rest = extra ++ tail) : extra = [] := by
  cases extra with
  | nil => rfl
  | cons u us =>
    cases (List.cons.inj more).1
    rw [eq,append,a,Int.zero_add] at b
    rw [p,Option.bind_some,walk,stop] at b
    contradiction

theorem cut (a : depth xs = 0) (b : depth ys = 0)
    (p : walk 0 0 xs = some 0) (q : walk 0 0 ys = some 0)
    (s : Break t) (k : Break u) (eq : xs ++ t :: left = ys ++ u :: right) :
    xs = ys ∧ t = u ∧ left = right := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,h,e⟩|⟨extra,h,e⟩
  · obtain rfl := shorter a p q s h e
    simp at h e
    exact ⟨h.symm,e⟩
  · obtain rfl := shorter b q p k h e
    simp at h e
    exact ⟨h,e.1.symm,e.2.symm⟩

private def params := [Argument.pass .In,.pass .Yield,.pass .Await]
private def short := Atom.call .ShortCircuitExpression params
private def conditionalRow := [short,.word [63],
  .call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await],
  .word [58],.call .AssignmentExpression params]

private theorem plain (p : Fits c env [short] xs) : Hidden 4 (xs.flatMap Node.span) := by
  unfold short at p
  cases p with
  | call s h more =>
    cases more
    simpa only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] using
      (summary h s).hidden (rank := 4) (by decide)

private theorem parts (p : Fits c env conditionalRow xs) :
    ∃ x t y u z, Marker false 4 x t (y ++ u :: z) ∧ depth y = 0 ∧
      walk 0 0 y = some 0 ∧ Break u ∧
      xs.flatMap Node.span = x ++ t :: (y ++ u :: z) ∧
      xs.map width = [x.length,1,y.length,1,z.length] := by
  unfold conditionalRow short at p
  cases p with
  | call s a more =>
    obtain ⟨t,_,rfl,question,mid⟩ := Holes.stripWord more
    cases mid with
    | call u b next =>
      obtain ⟨v,_,rfl,colon,k⟩ := Holes.stripWord next
      cases k with
      | @call _ _ z _ _ _ _ _ _ tail =>
        cases tail
        have rank : stamp t = (0,4) := by rw [stamp,question];rfl
        have stop : Break v := by rw [Break,label,colon];rfl
        exact ⟨_,t,_,v,z,⟨(summary a s).balance,by rw [rank],by rw [rank],
          (summary a s).hidden (by decide)⟩,
          (summary b u).balance,complete rfl u b,stop,by simp [Node.span],rfl⟩

private theorem exclusive (a : Fits c env [short] xs) (b : Fits c env conditionalRow ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : False := by
  obtain ⟨_,_,_,_,_,marker,_,_,_,e,_⟩ := parts b
  exact plain a _ _ _ (eq.trans e) marker.before marker.level

theorem conditional (c : Config) (n m d : Nat) : Safe c n m d .ConditionalExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have forms : rows c .ConditionalExpression = [[short],conditionalRow] := rfl
  rw [forms] at l r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
  have eq := p.span.trans q.span.symm
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · rcases bad with ⟨ne,_⟩|⟨_,_,ne⟩
    · exact ne rfl
    · exact ne (equalWidths a b rfl eq)
  · exact exclusive a b eq
  · exact exclusive b a eq.symm
  · obtain ⟨_,_,_,_,_,left,e,ok,t,f,h⟩ := parts a
    obtain ⟨_,_,_,_,_,right,g,valid,u,k,j⟩ := parts b
    obtain ⟨rfl,rfl,same⟩ := left.same right (f.symm.trans (eq.trans k))
    obtain ⟨rfl,rfl,rfl⟩ := cut e g ok valid t u same
    exact bad.elim (fun h => h.1 rfl) (fun b => b.2.2 (h.trans j.symm))

end Ecma262.Runtime.SourceAgreement.Localization.Counter
