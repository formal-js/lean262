module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteUnits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : CodePoint} {us : Units} {xs ys : Source} {u : Unit16}

/-- Every raw delimiter in the pattern's code points comes from a
single code unit, including between unmatched surrogate units. -/
theorem split_trigger (h : trigger p) (eq : decode us = xs ++ p :: ys) :
    ∃ a u b, us = a ++ u :: b ∧ single u = p ∧ decode a = xs ∧ decode b = ys := by
  induction us using scan.induct generalizing xs with
  | case1 => simp [decode,scan] at eq
  | case2 u =>
    cases xs with
    | nil =>
      have both : single u = p ∧ [] = ys := List.cons.inj eq
      exact ⟨[],u,[],rfl,both.1,rfl,both.2⟩
    | cons p ps => simp [decode,scan] at eq
  | case3 u v rest pair' ih =>
    rw [decode,scan,dite_eq_left pair',List.map_cons] at eq
    cases xs with
    | nil =>
      have bad : (pair u v pair').val = p.val := congrArg (fun p : CodePoint => p.val) (List.cons.inj eq).1
      simp [trigger] at h
      unfold pair at bad;dsimp only at bad;omega
    | cons q ps =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj eq
      obtain ⟨a,z,b,rfl,rfl,pre,post⟩ := ih suffix
      refine ⟨u :: v :: a,z,b,rfl,rfl,?_,post⟩
      rw [decode,scan,dite_eq_left pair',List.map_cons]
      exact congrArg (List.cons (pair u v pair')) pre
  | case4 u v rest no ih =>
    rw [decode,scan,dite_eq_right no,List.map_cons] at eq
    cases xs with
    | nil => exact ⟨[],u,v :: rest,rfl,(List.cons.inj eq).1,rfl,(List.cons.inj eq).2⟩
    | cons q ps =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj eq
      obtain ⟨a,z,b,split,rfl,pre,post⟩ := ih suffix
      refine ⟨u :: a,z,b,congrArg (List.cons u) split,rfl,?_,post⟩
      cases a with
      | nil => cases pre;rfl
      | cons w ws =>
        have h : v = w := (List.cons.inj split).1
        subst w
        rw [decode,scan,dite_eq_right no,List.map_cons]
        exact congrArg (List.cons (single u)) pre

private theorem values (h : trigger (single u)) :
    u = 47 ∨ u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 := by
  change u.val ∈ [47,10,13,8232,8233] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (.inl (Fin.ext h))))
  · exact .inr (.inr (.inr (.inr (Fin.ext h))))

private theorem emit_trigger (h : trigger (single u)) (rest : Units) :
    propose false (u :: rest) = emit u ++ propose false rest := by
  rcases values h with rfl|rfl|rfl|rfl|rfl <;> cases rest <;> rfl

theorem encode_trigger (h : trigger (single u)) (a b : Units) :
    decode (a ++ (emit u ++ b)) = decode a ++ (chunk (single u) ++ decode b) := by
  have stop : decode (emit u ++ b) = chunk (single u) ++ decode b := by
    rcases values h with rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl
  induction a using scan.induct with
  | case1 => exact stop
  | case2 z =>
    obtain ⟨rest,first⟩ : ∃ rest, emit u = 92 :: rest := by
      rcases values h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    rw [first,List.cons_append] at stop
    rw [List.singleton_append,first,List.cons_append,decode,scan,dite_eq_right
      (fun h => (show ¬ UTF16.trail 92 by decide) h.2)]
    exact congrArg (List.cons (single z)) stop
  | case3 u v xs h ih =>
    rw [List.cons_append,List.cons_append,decode,scan,dite_eq_left h,List.map_cons,
      decode,scan,dite_eq_left h,List.map_cons,List.cons_append]
    exact congrArg (List.cons (pair u v h)) ih
  | case4 u v xs h ih =>
    rw [List.cons_append,List.cons_append,decode,scan,dite_eq_right h,List.map_cons,
      decode,scan,dite_eq_right h,List.map_cons,List.cons_append]
    exact congrArg (List.cons (single u)) ih



theorem pts_append (xs ys : Grammar.Stream) :
    Inverse.pts (xs ++ ys) = Inverse.pts xs ++ Inverse.pts ys := List.flatMap_append

/-- The grammar transformation's output is exactly that of the UTF-16
implementation, without assuming the original string is well-formed. -/
theorem Plan.render {xs ys : Grammar.Stream} (plan : Plan xs ys)
    (orig : decode us = Inverse.pts xs) : decode (propose false us) = Inverse.pts ys := by
  induction plan generalizing us with
  | keep valid =>
    have ok : Valid .outside ((decode us).map Fin.val) .outside := by
      rw [orig,← Inverse.spelling_pts];exact valid
    rw [Tail.suffix ok,orig]
  | @next pre p xs ys valid h _ ih =>
    simp only [pts_append,Inverse.pts_input,List.singleton_append] at orig ⊢
    obtain ⟨a,u,b,rfl,rfl,left,right⟩ := split_trigger h orig
    have ok : Valid .outside ((decode a).map Fin.val) .outside := by
      rw [left,← Inverse.spelling_pts];exact valid
    rw [keep_prefix ok,emit_trigger h,encode_trigger h,left,ih right]

theorem Plan.printed {s : JSString} (plan : Plan (input (stringToCodePoints s)) (input ys))
    (fits : (propose false s.val).length < 2^53) : stringToCodePoints (proposed s fits) = ys := by
  have same := plan.render (us := s.val) (Inverse.pts_input _).symm
  rw [Inverse.pts_input] at same
  exact same

end Ecma262.RegExp.Reader.EscapedRewrite
