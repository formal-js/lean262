module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteMoves

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail
open UnicodeDisplay EscapedRewrite UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {b : Bool} {z : Unit16}

private theorem splice (inside out : Bool) (us vs : Units) (non : vs ≠ [])
    (ok : Valid (state inside) ((us.map single).map Fin.val) (state out)) :
    propose inside (us ++ vs) = us ++ propose out vs := by
  cases us with
  | nil =>
    have eq : state inside = state out := ok.2
    cases inside <;> cases out <;> first | contradiction | rfl
  | cons u us =>
    have step : allowed (state inside) u.val = true := (Bool.and_eq_true_iff.mp ok.1).1
    have rest : Valid (advance (state inside) u.val) ((us.map single).map Fin.val) (state out) :=
      ⟨(Bool.and_eq_true_iff.mp ok.1).2,ok.2⟩
    by_cases esc : u.val = 92
    · subst_vars
      rw [show u = 92 from Fin.ext esc] at rest ⊢
      cases us with
      | nil =>
        have impossible := rest.2
        cases inside <;> cases out <;> contradiction
      | cons v tail =>
        have allowed' : v.val ∉ [10,13,8232,8233] := by
          have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest.1).1).1
          simpa [single] using yes
        have keep : (Respell.special v).getD [92,v] = [92,v] := by
          simp at allowed'
          unfold Respell.special;split
          · rename_i h;rw [show v = 47 from Fin.ext h];rfl
          all_goals first | rfl | omega
        have below : Valid (state inside) ((tail.map single).map Fin.val) (state out) := by
          cases inside <;> exact ⟨(Bool.and_eq_true_iff.mp rest.1).2,rest.2⟩
        rw [List.cons_append,List.cons_append,propose,ite_eq_left (by rfl),keep]
        have next := splice inside out tail vs non below
        rw [next];rfl
    let next := if u.val = 91 then true else if u.val = 93 then false else inside
    have move : advance (state inside) u.val = state next := by
      unfold next
      by_cases a : u.val = 91
      · rw [a];cases inside <;> rfl
      by_cases b : u.val = 93
      · rw [b];cases inside <;> rfl
      cases inside <;> simp [advance,state,a,b]
    have same : (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) = [u] := by
      split
      · rfl
      rename_i no
      unfold Respell.special
      simp [allowed] at step
      split <;> first | rfl | omega | (cases inside <;> simp_all [state])
    rw [move] at rest
    rw [List.cons_append]
    have go : propose inside (u :: (us ++ vs)) =
        (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) ++
          propose next (us ++ vs) := by
      generalize eq : us ++ vs = input
      cases input with
      | nil => simp [non] at eq
      | cons a tail => rw [propose,ite_eq_right esc]
    rw [go,same,splice next out us vs non rest];rfl
termination_by us.length


private theorem emit_at {u : Unit16} (h : trigger (single u)) (ok : b = true → (single u).val ≠ 47)
    (rest : Units) : propose b (u :: rest) = emit u ++ propose b rest := by
  change u.val ∈ [47,10,13,8232,8233] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have vals : u = 47 ∨ u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 := by
    rcases h with h|h|h|h|h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (.inl (Fin.ext h))))
    · exact .inr (.inr (.inr (.inr (Fin.ext h))))
  rcases vals with rfl|rfl|rfl|rfl|rfl <;> cases b <;> cases rest <;>
    first | rfl | exact False.elim (ok rfl rfl)

/-- The UTF-16 scanner runs through all edits, even when the lexical
state between edits is inside a character class. -/
theorem Moves.render {xs ys : Grammar.Stream} {s t : State} (moves : Moves s xs ys t)
    {us : Units} (orig : decode us = Inverse.pts xs) (init : s = state b)
    (finish : t = .outside) : decode (propose b us) = Inverse.pts ys := by
  induction moves generalizing us b with
  | keep valid =>
    have ok : Valid (state b) ((us.map single).map Fin.val) .outside := by
      rw [Valid,←good_units,←walk_scan,←init,←finish]
      change Valid _ ((decode us).map Fin.val) _
      rw [orig,← Inverse.spelling_pts];exact valid
    rw [Tail.unchanged b us ok,orig]
  | @next s pre p inside xs ys t valid h side _ ih =>
    simp only [Ecma262.RegExp.Reader.EscapedRewrite.pts_append,Inverse.pts_input,List.singleton_append] at orig ⊢
    obtain ⟨a,u,w,rfl,rfl,left,right⟩ := split_trigger h orig
    have ok : Valid (state b) ((a.map single).map Fin.val) (state inside) := by
      rw [Valid,←good_units,←walk_scan,←init]
      change Valid _ ((decode a).map Fin.val) _
      rw [left,← Inverse.spelling_pts];exact valid
    rw [splice b inside _ _ (List.cons_ne_nil _ _) ok,emit_at h side,encode_trigger h,left,ih right rfl finish]

theorem Moves.printed {s : JSString} {ys : Source}
    (moves : Moves .outside (input (stringToCodePoints s)) (input ys) .outside)
    (fits : (propose false s.val).length < 2^53) : stringToCodePoints (proposed s fits) = ys := by
  have same := moves.render (b := false) (us := s.val) (Inverse.pts_input _).symm rfl rfl
  rw [Inverse.pts_input] at same
  exact same
end Ecma262.RegExp.Reader.ClassRewrite
