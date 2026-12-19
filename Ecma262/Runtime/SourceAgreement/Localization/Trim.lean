module

public import Ecma262.Runtime.SourceAgreement.Localization.Elision

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar Layouts

/-- Strip a fixed token immediately before a fixed suffix or after a
fixed prefix of the projected rule. -/
theorem stripWord (p : Fits c env (.word x :: ls) xs) :
    ∃ t ys, xs = .terminal [t] :: ys ∧ t.text.map Fin.val = x ∧ Fits c env ls ys := by
  cases p with
  | word t next => exact ⟨_,_,rfl,rfl,next⟩

theorem stripLast (p : Fits c env (ls ++ [.word x]) xs) :
    ∃ ys t, xs = ys ++ [.terminal [t]] ∧ t.text.map Fin.val = x ∧ Fits c env ls ys := by
  have h := p.reverse
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  obtain ⟨t,zs,eq,e,k⟩ := stripWord h
  have back := k.reverse
  rw [List.reverse_reverse] at back
  exact ⟨_,_,by rw [←List.reverse_reverse xs,eq,List.reverse_cons],e,back⟩

def Framed (l r : List Nat) (body : List Atom) := .word l :: (body ++ [.word r])

theorem trim (p : Fits c env (Framed l r body) xs) :
    ∃ ys first last, xs.flatMap Node.span = first :: (ys.flatMap Node.span ++ [last]) ∧
      xs.map width = 1 :: (ys.map width ++ [1]) ∧ Fits c env body ys := by
  obtain ⟨first,_,rfl,_,q⟩ := stripWord p
  obtain ⟨_,last,rfl,_,a⟩ := stripLast q
  exact ⟨_,first,last,by simp [Node.span],by simp [width,Node.span],a⟩

theorem sameInside (eq : a :: (xs ++ [b]) = u :: (ys ++ [v])) : xs = ys :=
  (List.append_inj' (List.cons.inj eq).2 rfl).1

theorem trailing (x : left = [] ∨ Listed left) (y : right = [] ∨ Listed right)
    (a : Only xs) (b : Only ys) (eq : left ++ xs = right ++ ys) :
    left = right ∧ xs = ys := by
  have strip {u v tail : Stream} (p : u = [] ∨ Listed u) (all : Only tail)
      (e : u = v ++ tail) : tail = [] := by
    rcases p with empty|ok
    · exact (List.append_eq_nil_iff.mp (e.symm.trans empty)).2
    · exact ok.noRun e all
  rcases List.append_eq_append_iff.mp eq with ⟨extra,k,h⟩|⟨extra,k,h⟩
  · rw [h,Only,List.all_append] at a
    obtain rfl := strip y (Bool.and_eq_true_iff.mp a).1 k
    simp [k,h]
  · rw [h,Only,List.all_append] at b
    obtain rfl := strip x (Bool.and_eq_true_iff.mp b).1 k
    simp [k,h]

end Ecma262.Runtime.SourceAgreement.Localization.Holes
