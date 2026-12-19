module

public import Ecma262.Runtime.PatternAudit.Compiler
public import Ecma262.Runtime.PatternAudit.Offsets
public import Ecma262.RegExp.Executable.Total

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp

variable {m : Mode} {s : JSString} {i : Nat} {result : MatchResult} {slots : Slots}

def record (m : Mode) (s : JSString) (c : CaptureRange (characters m s).length) : MatchRecord :=
  ⟨offset m s c.start,offset m s c.stop⟩

/-- Witness from the logical character domain, before UTF-16 conversion.
The index update and the capture list are both those of the same match. -/
structure Hit (m : Mode) (s : JSString) (i count : Nat) (result : MatchResult) where
  valid : i ≤ s.val.length
  state : MatchState (characters m s).length
  advanced : (position m s i valid).val ≤ state.index
  size : state.captures.length = count
  stop : result.stop = offset m s state.index
  captures : result.captures = state.captures.map (Option.map (record m s))

private theorem finish {count : Nat} {state : MatchState (characters m s).length}
    (valid : i ≤ s.val.length)
    (advanced : (position m s i valid).val ≤ state.index)
    (size : state.captures.length = count)
    (eq : convertMatch s (hasEitherUnicodeFlag m) state = result) :
    Nonempty (Hit m s i count result) := by
  subst result
  refine ⟨⟨valid,state,advanced,size,?_,?_⟩⟩ <;> cases m <;> rfl

/-- Inversion of the semantic matcher, with no well-formedness hypothesis.
Compiler absence, assertion failure, and ordinary miss cannot imply a hit. -/
theorem hit (eq : RegExp.matchAt slots s i = some (some result)) :
    Nonempty (Hit (modeOf slots.flags) s i
      (countLeftCapturingParensWithin slots.pattern) result) := by
  unfold RegExp.matchAt at eq
  dsimp only at eq
  cases ok : RegExp.compile slots.pattern slots.annexB slots.record with
  | none => rw [ok] at eq; cases eq
  | some f =>
    rw [ok] at eq
    simp only [Option.bind_eq_bind, Option.bind_some] at eq
    split at eq
    · rename_i valid
      unfold finishMatch at eq
      split at eq
      · cases eq
      · cases eq
      · rename_i state done
        have outcome := compiled ok done
        exact finish valid outcome.1 outcome.2 (Option.some.inj (Option.some.inj eq))
    · cases eq

theorem executable_hit (eq : (Executable.Total.run slots s i).map Subtype.val =
    some (some result)) :
    Nonempty (Hit (modeOf slots.flags) s i
      (countLeftCapturingParensWithin slots.pattern) result) :=
  hit ((Executable.Total.run_eq _ _ _).symm.trans eq)

namespace Hit
variable {count : Nat} (w : Hit m s i count result)
include w

theorem endBound : result.stop ≤ s.val.length := by
  rw [w.stop]; exact bounded _ _ w.state.bounded

theorem count_eq : result.captures.length = count := by
  rw [w.captures, List.length_map,w.size]

theorem capture_at (j : Nat) :
    result.captures[j]? = w.state.captures[j]?.map (Option.map (record m s)) := by
  rw [w.captures,List.getElem?_map]

/-- A backward *UTF-16* interval is possible exactly for an empty match
starting inside a pair in a Unicode mode. No nonempty forward match and
no BMP match can have this defect. -/
theorem reversed :
    result.stop < i ↔
      (position m s i w.valid).val = w.state.index ∧
      hasEitherUnicodeFlag m = true ∧ interior s.val i := by
  rw [w.stop,← interior_iff m s i w.valid]
  have adv := w.advanced
  rcases Nat.eq_or_lt_of_le adv with e|lt
  · rw [e]; simp
  · have bound := w.state.bounded
    have step := monotone m s (a := (position m s i w.valid).val + 1) lt bound
    have near := (containing m s i w.valid).2.2
    omega

theorem displacement :
    i - offset m s (position m s i w.valid).val ≤ 1 ∧ i ≤ result.stop+1 := by
  rw [w.stop]
  have gap := (containing m s i w.valid).2.1
  have lower := monotone m s w.advanced w.state.bounded
  omega

/-- The reported start never follows the end of the match, and the
reported interval is exactly the matched segment, even when lastIndex
lies inside a surrogate pair. -/
theorem reported :
    matchStart s (hasEitherUnicodeFlag m) i ≤ result.stop ∧
    (s.val.drop (matchStart s (hasEitherUnicodeFlag m) i)).take
      (result.stop - matchStart s (hasEitherUnicodeFlag m) i) =
      segment m s (position m s i w.valid).val w.state.index := by
  rw [matchStart_offset m s i w.valid,w.stop]
  exact ⟨monotone m s w.advanced w.state.bounded,slice _ _ _ _ w.advanced w.state.bounded⟩

theorem whole :
    (s.val.drop i).take (result.stop-i) =
      (segment m s (position m s i w.valid).val w.state.index).drop
        (i-offset m s (position m s i w.valid).val) := by
  rw [← slice _ _ _ _ w.advanced w.state.bounded, w.stop, List.drop_take,List.drop_drop]
  have lo := (containing m s i w.valid).1
  rw [Nat.add_sub_of_le lo, Nat.sub_sub, Nat.add_sub_of_le lo]
end Hit

end Ecma262.Runtime.PatternAudit
