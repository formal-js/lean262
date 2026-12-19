module

public import Ecma262.Runtime.PatternAudit.Ordinary
public import Ecma262.Runtime.RegExpReplaceAudit.Collection

@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp RegExpReplaceAudit UTF16

/-- An ordinary failed attempt can never put the next position in the
interior of a pair. In particular the first attempt is the only one that
could have this issue, regardless of the initial lastIndex. -/
theorem advance_outside (s : JSString) (i : Nat) :
    ¬ interior s.val (advanceStringIndex s i true) := by
  rw [advance]
  simp only [Bool.true_and]
  split
  · rename_i yes
    unfold pairAt at yes
    split at yes
    · rename_i bound
      have trail := (of_decide_eq_true yes).2
      rintro ⟨u,v,e,_,lead,_⟩
      rw [List.getElem?_eq_getElem bound] at e
      cases e
      unfold UTF16.lead UTF16.trail at *
      omega
    · contradiction
  · rename_i no
    rintro ⟨u,v,e,f,l,t⟩
    have a := List.getElem?_eq_some_iff.mp e
    have b := List.getElem?_eq_some_iff.mp f
    obtain ⟨ha,rfl⟩ := a
    obtain ⟨hb,rfl⟩ := b
    exact no (by rw [pairAt,dite_eq_left hb]; exact decide_eq_true ⟨l,t⟩)

variable {s : JSString} {i j : Nat} {result : MatchResult} {slots : Slots}

def Aligned (m : Mode) (s : JSString) (i : Nat) :=
  hasEitherUnicodeFlag m = true → ¬ interior s.val i

theorem Attempts.clean (attempts : Attempts slots s j result i)
    (ok : Aligned (modeOf slots.flags) s i) : Aligned (modeOf slots.flags) s j := by
  induction attempts with
  | found => exact ok
  | miss _ _ _ _ ih =>
    apply ih
    intro u
    rw [u]
    exact advance_outside _ _

theorem Attempts.restarted (attempts : Attempts slots s j result i) (changed : i ≠ j) :
    Aligned (modeOf slots.flags) s j := by
  cases attempts with
  | found => contradiction
  | miss _ _ _ more =>
    apply more.clean
    intro u
    rw [u]
    exact advance_outside _ _

theorem Hit.aligned {m : Mode} {n : Nat} (w : Hit m s i n result)
    (ok : Aligned m s i) :
    offset m s (position m s i w.valid).val = i ∧ i ≤ result.stop ∧
    (StringFn.interval s i result.stop).val =
      segment m s (position m s i w.valid).val w.state.index := by
  have exactStart := Nat.le_antisymm (containing m s i w.valid).1 (Nat.le_of_not_lt (fun lt =>
    let ⟨u,bad⟩ := (interior_iff m s i w.valid).mp lt
    ok u bad))
  have lower := monotone m s w.advanced w.state.bounded
  rw [exactStart, ← w.stop] at lower
  refine ⟨exactStart,lower,?_⟩
  simpa only [StringFn.interval,exactStart,Nat.sub_self,List.drop_zero] using w.whole

end Ecma262.Runtime.PatternAudit
