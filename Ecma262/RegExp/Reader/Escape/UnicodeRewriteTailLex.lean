module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteTailScan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar Respell Respell.Mixed UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Tail

private theorem high {n : Nat} (st : State) (big : 8233 < n) :
    allowed st n = true ∧ advance st n = advance st 128 := by
  constructor
  · simp [allowed];omega
  have a : n ≠ 42 := by omega
  have b : n ≠ 91 := by omega
  have c : n ≠ 92 := by omega
  have d : n ≠ 93 := by omega
  cases st <;> simp [advance]

theorem good_units (us : Units) (st : State) :
    good st ((decode us).map Fin.val) = good st ((us.map single).map Fin.val) := by
  induction us using scan.induct generalizing st with
  | case1 | case2 => rfl
  | case3 u v xs h ih =>
    rw [decode,scan,dite_eq_left h]
    have huge : 8233 < (pair u v h).val := by unfold pair;dsimp;omega
    have hu : 8233 < u.val := by have := h.1.1;omega
    have hv : 8233 < v.val := by have := h.2.1;omega
    simp only [List.map_cons,good,single]
    rw [(high st huge).1,(high st huge).2,(high st hu).1,(high st hu).2,
      (high _ hv).1,(high _ hv).2]
    have same : advance (advance st 128) 128 = advance st 128 := by cases st <;> rfl
    rw [same]
    exact ih _
  | case4 u v xs no ih =>
    rw [decode,scan,dite_eq_right no]
    exact congrArg (fun rest => allowed st u.val && rest) (ih (advance st u.val))

def state (inside : Bool) : State := if inside then .inside else .outside

private theorem escapes (u : Unit16) (s : State) (ok : allowed s u.val) :
    (Respell.special u).getD [92,u] = [92,u] := by
  simp [allowed] at ok
  unfold Respell.special
  split
  · rename_i eq; rw [show u = 47 from Fin.ext eq];rfl
  all_goals first | rfl | omega

private theorem emit_same (u : Unit16) (s : State) (ok : allowed s u.val)
    (notSlash : u.val ≠ 47) : emit u = [u] := by
  simp [allowed] at ok
  unfold emit Respell.special
  split <;> first | rfl | omega

/-- A complete legal suffix is untouched by the actual spelling
proposal, including the slash in an escape and a slash in a class. -/
theorem unchanged (inside : Bool) (us : Units)
    (ok : Valid (state inside) ((us.map single).map Fin.val) .outside) :
    propose inside us = us := by
  induction inside,us using propose.induct with
  | case1 => rfl
  | case2 inside u =>
    have ne : u.val ≠ 47 := by
      intro is
      have eq : u = 47 := Fin.ext is
      subst u
      cases inside
      · exact Bool.noConfusion ok.1
      · exact State.noConfusion ok.2
    exact emit_same u (state inside) (Bool.and_eq_true_iff.mp ok.1).1 ne
  | case3 inside u v rest esc ih =>
    have eq : u = 92 := Fin.ext esc
    subst u
    have tail := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).2
    have valid : Valid (state inside) ((rest.map single).map Fin.val) .outside := by
      cases inside <;> exact ⟨tail.2,ok.2⟩
    rw [propose,ite_eq_left (show (92 : Unit16).val = 92 from rfl),
      escapes v (advance (state inside) 92) tail.1,ih valid]
    rfl
  | case4 inside u v rest no next ih =>
    have step : advance (state inside) u.val = state next := by
      unfold next
      by_cases a : u.val = 91
      · rw [a];cases inside <;> rfl
      by_cases b : u.val = 93
      · rw [b];cases inside <;> rfl
      cases inside <;> simp [state,a,b,advance]
    obtain ⟨pass,more⟩ := Bool.and_eq_true_iff.mp ok.1
    have valid : Valid (state next) (((v :: rest).map single).map Fin.val) .outside := by
      rw [←step]
      exact ⟨more,ok.2⟩
    have emit' : (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) = [u] := by
      split
      · rfl
      · rename_i h
        apply emit_same u (state inside) pass
        intro slash
        cases inside
        · change allowed .outside u.val = true at pass
          rw [slash] at pass; contradiction
        · simp [slash] at h
    rw [propose,ite_eq_right no]
    change (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]) ++
      propose next (v :: rest) = _
    rw [emit',ih valid]
    rfl

theorem suffix {us : Units} (ok : Valid .outside ((decode us).map Fin.val) .outside) :
    propose false us = us := by
  apply unchanged
  rw [Valid,← good_units,← walk_scan]
  exact ok

end Tail

end Ecma262.RegExp.Reader.UnicodeRewrite
