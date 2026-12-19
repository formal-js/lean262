module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewrite

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar Respell Respell.Mixed UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Tail

def decode (us : Units) := (scan us).map Read.point

theorem bar (us vs : Units) : decode (us ++ 124 :: vs) = decode us ++ 124 :: decode vs := by
  have stop (vs : Units) : decode (124 :: vs) = 124 :: decode vs := by
    cases vs <;> rfl
  induction us using scan.induct with
  | case1 => exact stop vs
  | case2 u =>
    rw [List.singleton_append,decode,scan,dite_eq_right (by exact fun h => (show ¬ trail 124 by decide) h.2)]
    exact congrArg (List.cons (single u)) (stop vs)
  | case3 u v xs h ih =>
    rw [List.cons_append,List.cons_append,decode,scan,dite_eq_left h,List.map_cons,
      decode,scan,dite_eq_left h,List.map_cons,List.cons_append]
    exact congrArg (List.cons (pair u v h)) ih
  | case4 u v xs h ih =>
    rw [List.cons_append,List.cons_append,decode,scan,dite_eq_right h,List.map_cons,
      decode,scan,dite_eq_right h,List.map_cons,List.cons_append]
    exact congrArg (List.cons (single u)) ih

/-- Recover the exact unit split at the original bar. Pairing is
unchanged at the boundary, including when the prefix ends in a lone
lead surrogate or the suffix starts in a lone trail surrogate. -/
theorem split {xs ys : Source} {us : Units} (eq : decode us = xs ++ 124 :: ys) (flat : Flat xs) :
    ∃ a b, us = a ++ 124 :: b ∧ Admits a ∧ decode a = xs ∧ decode b = ys := by
  induction us using scan.induct generalizing xs with
  | case1 => simp [decode,scan] at eq
  | case2 u =>
    cases xs with
    | nil =>
      have h : single u = 124 ∧ [] = ys := List.cons.inj eq
      have hu : u = 124 := Fin.ext (congrArg (fun p : CodePoint => p.val) h.1)
      exact ⟨[],[],by rw [hu];rfl,by simp [Admits],rfl,h.2⟩
    | cons p ps => simp [decode,scan] at eq
  | case3 u v rest pair' ih =>
    rw [decode,scan,dite_eq_left pair',List.map_cons] at eq
    cases xs with
    | nil =>
      have bad : (pair u v pair').val = 124 := congrArg (fun p : CodePoint => p.val) (List.cons.inj eq).1
      unfold pair at bad;dsimp only at bad;omega
    | cons p ps =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj eq
      obtain ⟨a,b,rfl,small,pre,post⟩ := ih suffix (fun q m => flat q (.tail _ m))
      refine ⟨u :: v :: a,b,rfl,?_,?_,post⟩
      · intro x m
        simp only [List.mem_cons] at m
        have hu := pair'.1.1
        have hv := pair'.2.1
        rcases m with rfl|rfl|mem
        · simp [Simple];omega
        · simp [Simple];omega
        · exact small x mem
      · rw [decode,scan,dite_eq_left pair',List.map_cons]
        exact congrArg (List.cons (pair u v pair')) pre
  | case4 u v rest no ih =>
    rw [decode,scan,dite_eq_right no,List.map_cons] at eq
    cases xs with
    | nil =>
      have hu : u = 124 := Fin.ext (congrArg (fun p : CodePoint => p.val) (List.cons.inj eq).1)
      exact ⟨[],v :: rest,by rw [hu];rfl,by simp [Admits],rfl,(List.cons.inj eq).2⟩
    | cons p ps =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj eq
      obtain ⟨a,b,split,small,pre,post⟩ := ih suffix (fun q m => flat q (.tail _ m))
      refine ⟨u :: a,b,congrArg (List.cons u) split,?_,?_,post⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|m
        · exact flat _ (.head _)
        exact small x m
      · cases a with
        | nil => cases pre;rfl
        | cons z zs =>
          have h : v = z := (List.cons.inj split).1
          subst z
          rw [decode,scan,dite_eq_right no,List.map_cons]
          exact congrArg (List.cons (single u)) pre

end Tail

end Ecma262.RegExp.Reader.UnicodeRewrite
