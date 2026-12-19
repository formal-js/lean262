module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteParser

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {xs ys : Source} {us vs : Units} {cp : CodePoint}

private theorem literal_end (inside : Bool) (u : Unit16)
    (ok : Valid (state inside) ((([u] : Units).map single).map Fin.val) .outside) :
    u.val ≠ 92 ∧ (if u.val = 91 then true else if u.val = 93 then false else inside) = false ∧
      (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) = [u] := by
  have step : advance (state inside) u.val = .outside := ok.2
  have no : u.val ≠ 92 := by intro h;rw [h] at step;cases inside <;> contradiction
  refine ⟨no,?_,?_⟩
  · by_cases a : u.val = 91
    · rw [a] at step;cases inside <;> contradiction
    by_cases b : u.val = 93
    · simp [b]
    cases inside
    · simp [a]
    simp [state,advance] at step
  · split
    · rfl
    exact Tail.unchanged inside [u] ok

/-- At a completed lexical boundary the implementation restarts
outside a class. A prefix ending in a pending backslash would not
admit this decomposition. -/
theorem keep_then (inside : Bool) (us vs : Units)
    (ok : Valid (state inside) ((us.map single).map Fin.val) .outside) :
    propose inside (us ++ vs) = us ++ propose false vs := by
  have fixed := Tail.unchanged inside us ok
  induction inside,us using propose.induct with
  | case1 inside =>
    have endState : state inside = .outside := ok.2
    cases inside <;> first | contradiction | rfl
  | case2 inside u =>
    obtain ⟨no,final,same⟩ := literal_end _ _ ok
    cases vs with
    | nil => exact fixed.trans (List.append_nil _).symm
    | cons v rest =>
      rw [List.singleton_append,propose,ite_eq_right no]
      change (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) ++
        propose (if u.val = 91 then true else if u.val = 93 then false else inside) (v :: rest) = _
      rw [same,final]
  | case3 inside u v rest esc ih =>
    have eq : u = 92 := Fin.ext esc
    subst u
    have after := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).2).2
    have tail : Valid (state inside) ((rest.map single).map Fin.val) .outside := by
      cases inside <;> exact ⟨after,ok.2⟩
    have unchanged := Tail.unchanged _ _ tail
    rw [propose,ite_eq_left esc,unchanged] at fixed
    rw [List.cons_append,List.cons_append,propose,ite_eq_left esc,ih tail unchanged,← List.append_assoc,fixed]
  | case4 inside u v rest no next ih =>
    have step : advance (state inside) u.val = state next := by
      unfold next
      by_cases a : u.val = 91
      · rw [a];cases inside <;> rfl
      by_cases b : u.val = 93
      · rw [b];cases inside <;> rfl
      cases inside <;> simp [state,a,b,advance]
    have tail : Valid (state next) (((v :: rest).map single).map Fin.val) .outside := by
      rw [←step]
      exact ⟨(Bool.and_eq_true_iff.mp ok.1).2,ok.2⟩
    have same := Tail.unchanged _ _ tail
    rw [propose,ite_eq_right no] at fixed
    change (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) ++
      propose next (v :: rest) = _ at fixed
    rw [same] at fixed
    rw [List.cons_append,List.cons_append,propose,ite_eq_right no]
    change (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) ++
      propose next ((v :: rest) ++ vs) = _
    rw [ih tail same,← List.append_assoc,fixed]

theorem keep_prefix (ok : Valid .outside ((decode us).map Fin.val) .outside) (vs : Units) :
    propose false (us ++ vs) = us ++ propose false vs := by
  apply keep_then
  rw [Valid,← good_units,← walk_scan]
  exact ok

end Ecma262.RegExp.Reader.EscapedRewrite
