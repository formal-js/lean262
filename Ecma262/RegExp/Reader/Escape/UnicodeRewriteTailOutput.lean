module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteTailLex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

namespace Tail
variable {xs ys : Source} {s : JSString}

def proposed (s : JSString) (fits : (propose false s.val).length < 2^53) : JSString :=
  ⟨propose false s.val,fits⟩

theorem bound (inside : Bool) (us : Units) : (propose inside us).length ≤ 6 * us.length := by
  have basic (x : Unit16) (fallback : Units) (short : fallback.length ≤ 6) :
      ((Respell.special x).getD fallback).length ≤ 6 := by
    unfold Respell.special
    split <;> first | exact short | simp [Escape.unicodeEscape]
  induction inside,us using propose.induct with
  | case1 => simp [propose]
  | case2 _ u => exact basic u [u] (by simp)
  | case3 inside u v rest esc ih =>
    rw [propose,ite_eq_left esc,List.length_append,List.length_cons,List.length_cons]
    have prior := basic v [u,v] (by simp)
    omega
  | case4 inside u v rest ne next ih =>
    rw [propose,ite_eq_right ne]
    have prior : (if inside && u.val == 47 then [u] else (Respell.special u).getD [u]).length ≤ 6 := by
      split
      · simp
      · exact basic _ _ (by simp)
    change ((_ : Units) ++ propose next (v :: rest)).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

theorem after_bar (us vs : Units) (flat : Admits us) (fixed : propose false vs = vs) :
    propose false (us ++ 124 :: vs) = us.flatMap emit ++ 124 :: vs := by
  induction us with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs => exact congrArg (List.cons 124) fixed
  | cons u us ih =>
    have h := flat u (.head _)
    simp [Simple] at h
    rw [List.cons_append,List.flatMap_cons,List.append_assoc,← ih (fun v m => flat v (.tail _ m))]
    cases us <;> simp only [List.nil_append,List.cons_append] <;>
      rw [propose,ite_eq_right h.1,ite_eq_right (show u.val ≠ 91 by grind),
        ite_eq_right (show u.val ≠ 93 by grind)] <;> rfl

/-- The suffix remains byte-for-byte the same. In particular the
proposal does not double-escape a pre-existing slash escape. -/
theorem text (eq : stringToCodePoints s = xs ++ 124 :: ys) (flat : Flat xs)
    (ok : Valid .outside (ys.map Fin.val) .outside) (fits) :
    stringToCodePoints (proposed s fits) = xs.flatMap chunk ++ 124 :: ys := by
  obtain ⟨a,b,original,small,pre,post⟩ := Tail.split (us := s.val) eq flat
  have fix : propose false b = b := suffix (by rw [post];exact ok)
  change decode (propose false s.val) = _
  have map : decode (a.flatMap emit) = xs.flatMap chunk := by
    rw [← pre]; exact Mixed.decoded a
  rw [original,after_bar a b small fix,bar,map,post]

private theorem ends {z : Source} (finish : Closed z) :
    walk .first ((z ++ [124]).map Fin.val) = .outside := by
  rw [List.map_append,UnicodeDisplay.append]
  rcases List.mem_cons.mp finish with h|h
  · rw [h];rfl
  · rw [List.mem_singleton.mp h];rfl

theorem visible_output (flat : Flat xs) (safe : good .outside (ys.map Fin.val)) :
    visible (xs.flatMap chunk ++ 124 :: ys) := by
  let k : Context := ⟨false,true,true,rfl⟩
  have read := assemble _ (escaped_term k) xs flat
  obtain ⟨d,_⟩ := at_root read
  have closed := UnicodeDisplay.closed (c := k.cfg) k.main d
  have pre := Bool.and_eq_true_iff.mp (UnicodeRewrite.printable (ys := []) flat (by simp [Clear]))
  refine Bool.and_eq_true_iff.mpr ⟨by simp,?_⟩
  rw [← List.singleton_append,← List.append_assoc,List.map_append,good_append,ends closed,pre.2]
  exact safe

theorem legal_suffix (flat : Flat xs) (safe : good .outside (ys.map Fin.val))
    (closed : Closed (xs ++ 124 :: ys)) : Valid .outside (ys.map Fin.val) .outside := by
  let k : Context := ⟨false,true,true,rfl⟩
  have read := assemble _ (plain k) xs flat
  rw [show xs.flatMap (fun a => [a]) = xs by simp] at read
  obtain ⟨d,_⟩ := at_root read
  have pre := UnicodeDisplay.closed (c := k.cfg) k.main d
  rw [← List.singleton_append,← List.append_assoc,Closed,List.map_append,UnicodeDisplay.append,
    ends pre] at closed
  refine ⟨safe,?_⟩
  rcases List.mem_cons.mp closed with bad|yes
  · have never (s : State) (ns : List Nat) (used : s ≠ .first) : walk s ns ≠ .first := by
      induction ns generalizing s with
      | nil => exact used
      | cons n ns ih =>
        exact ih _ (by unfold advance;split <;> decide)
    exact (never .outside _ (by decide) bad).elim
  exact List.mem_singleton.mp yes

end Tail

end Ecma262.RegExp.Reader.UnicodeRewrite
