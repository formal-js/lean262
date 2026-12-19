module

public import Ecma262.RegExp.Executable.Sets.Operations

@[expose] public section

namespace Ecma262.RegExp.Executable
variable {m : Mode} {s : CharSet m}

namespace Enumeration

abbrev size (m : Mode) := if m == .bmp then 65536 else 1114112

/-- At the start of an iteration, the already visited prefix of the
character domain contains either the candidate or no members. -/
def Seen (s : CharSet m) (remaining : Nat) (candidate : Option m.Character) : Prop :=
  ∀ x, candidate = some x ↔ x.val + remaining < size m ∧ s.contains x

theorem initial (s : CharSet m) : Seen s (size m) none := by
  intro x
  exact ⟨by intro h; contradiction,fun h => False.elim (by have := h.1; omega)⟩

theorem skip (seen : Seen s (n+1) candidate) (x : m.Character) (pos : x.val + (n+1) = size m)
    (miss : ¬s.contains x) : Seen s n candidate := by
  intro y
  rw [seen y]
  constructor
  · exact fun h => ⟨by have := h.1; omega,h.2⟩
  · rintro ⟨lt,hit⟩
    have ne : y.val ≠ x.val := fun eq => miss (Fin.ext eq ▸ hit)
    exact ⟨by omega,hit⟩

theorem first (seen : Seen s (n+1) none) (x : m.Character) (pos : x.val + (n+1) = size m)
    (hit : s.contains x) : Seen s n (some x) := by
  intro y
  constructor
  · intro eq
    cases eq
    exact ⟨by omega,hit⟩
  · rintro ⟨lt,hy⟩
    have prior : ¬(y.val + (n+1) < size m) := by
      intro passed
      have := (seen y).mpr ⟨passed,hy⟩
      contradiction
    exact congrArg some (Fin.ext (by omega))

theorem second (seen : Seen s (n+1) (some a)) (x : m.Character) (pos : x.val + (n+1) = size m)
    (hit : s.contains x) : ¬s.exactlyOne := by
  obtain ⟨old,ha⟩ := (seen a).mp rfl
  exact different a x ha hit (fun eq => by subst a; omega)

theorem complete (only : s.onlyCharacters) (seen : Seen s 0 candidate) :
    ∀ x, candidate = some x ↔ s = .singleton x := by
  have all (y : m.Character) : candidate = some y ↔ s.contains y := by
    rw [seen y, Nat.add_zero,and_iff_right y.isLt]
  intro x
  constructor
  · intro eq
    apply CharSet.ext
    intro xs
    rw [singleton_mem]
    constructor
    · intro hit
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (only _ hit)
      exact congrArg (fun c => [c]) (Option.some.inj (((all y).mpr hit).symm.trans eq))
    · intro value
      rw [value]
      exact (all x).mp eq
  · intro eq
    apply (all x).mpr
    rw [eq]
    rfl

/-- The upper bound is the actual size of the character domain. Each
possible code unit or code point is tested at most once. A second hit
terminates the computation immediately. -/
def scan (view : View s) (only : s.onlyCharacters) :
    (n : Nat) → n ≤ size m → (candidate : Option m.Character) → Seen s n candidate → Status s
  | 0,_,candidate,seen => ⟨candidate,complete only seen⟩
  | n+1,bound,candidate,seen =>
    let x : m.Character := ⟨size m - (n+1),by change size m - (n+1) < size m; omega⟩
    have pos : x.val + (n+1) = size m := Nat.sub_add_cancel bound
    match view.member [x] with
    | .isFalse miss => scan view only n (by omega) candidate (skip seen x pos miss)
    | .isTrue hit =>
      match candidate with
      | none => scan view only n (by omega) (some x) (first seen x pos hit)
      | some _ => notOne (second seen x pos hit)
termination_by structural n _ _ _ => n

end Enumeration

def enumerate (view : View s) (only : s.onlyCharacters) : Status s :=
  Enumeration.scan view only _ (Nat.le_refl _) none (Enumeration.initial s)

/-- A v-mode set can contain arbitrarily long strings, so a scan of its
characters alone cannot determine whether the set is a singleton.
Precomputed status remains valid in every mode. -/
def status (view : View s) : Option (Status s) :=
  match view.unique with
  | some info => some info
  | none =>
    if ordinary : m ≠ .unicodeSets then
      some (enumerate view (CharSet.onlyCharacters_of_not_sets s ordinary))
    else none

theorem status_total (view : View s) (ordinary : m ≠ .unicodeSets) :
    (status view).isSome = true := by
  unfold status
  split
  · rfl
  · simp [ordinary]

end Ecma262.RegExp.Executable
