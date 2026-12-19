module

public import Ecma262.Grammar.Summary.Modes
public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {c : Config} {g g' : NT → List Rule} {ρ : Env} {body : List Atom}
    {ts rest : Stream} {n : NT} {args : List Argument}

/-- Changing the unreferenced productions preserves the exact forest
of any supported derivation. A token's own lexical subtree is transferred
on its code-point input and the consumed prefixes stay fixed. -/
private theorem transport (names : NT → Bool)
    (closed : ∀ n, names n = true → (rows n).all (fun r => r.rhs.all (uses names)) = true)
    (d : Derivation c g ρ body ts rest)
    (matchRows : ∀ n, names n = true → g n = rows n)
    (target : ∀ n, names n = true → g' n = rows n)
    (allowed : body.all (uses names) = true) :
    ∃ e : Derivation c g' ρ body ts rest, e.forest = d.forest := by
  induction d with
  | done => exact ⟨.done,rfl⟩
  | chars eq _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.chars eq e,congrArg (_ :: ·) same⟩
  | char ok _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.char ok e,congrArg (_ :: ·) same⟩
  | word eq _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.word eq e,congrArg (_ :: ·) same⟩
  | noLT sameLine _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.noLT sameLine e,same⟩
  | look ok _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.look ok e,same⟩
  | skip _ ih =>
    obtain ⟨e,same⟩ := ih (Bool.and_eq_true_iff.mp allowed).2
    exact ⟨.skip e,same⟩
  | take _ ih =>
    obtain ⟨e,same⟩ := ih allowed
    exact ⟨.take e,same⟩
  | call row enabled _ check _ sub tail =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp allowed
    rw [matchRows _ here] at row
    obtain ⟨a,ha⟩ := sub (List.all_eq_true.mp (closed _ here) _ row)
    obtain ⟨b,hb⟩ := tail more
    refine ⟨.call (by rw [target _ here]; exact row) enabled a check b,?_⟩
    simp only [Derivation.forest,ha,hb]
  | token _ _ sub tail =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨a,ha⟩ := sub (Bool.and_eq_true_iff.mpr ⟨here,rfl⟩)
    obtain ⟨b,hb⟩ := tail more
    refine ⟨.token a b,?_⟩
    simp only [Derivation.forest,ha,hb]

/-- Agreement on *each* forest is stronger than agreement on recognition.
It preserves ambiguities, full lexical children and production parameters. -/
theorem forests (names : NT → Bool)
    (closed : ∀ n, names n = true → (rows n).all (fun r => r.rhs.all (uses names)) = true)
    (agree : ∀ n, names n = true → productions c n = rows n)
    (allowed : body.all (uses names) = true) (xs : List Node) :
    (∃ d : Derivation c (productions c) ρ body ts rest, d.forest = xs) ↔
    (∃ d : Derivation c rows ρ body ts rest, d.forest = xs) := by
  constructor
  · rintro ⟨d,rfl⟩
    exact transport names closed d agree (fun _ _ => rfl) allowed
  · rintro ⟨d,rfl⟩
    exact transport names closed d (fun _ _ => rfl) agree allowed

abbrev Goal (c : Config) (n : NT) (args : List Argument) (ts : Stream) :=
  Derivation c rows (fun _ => false) [.call n args] ts []

theorem goal_forests {p : Part} (member : n ∈ entries p) (off : c.annexB = false)
    (xs : List Node) :
    (∃ d : Parse c n args ts, d.forest = xs) ↔ (∃ d : Goal c n args ts, d.forest = xs) :=
  forests (body := [.call n args]) listed (fun m _ => closure m) (fun _ => plain off)
    (Bool.and_eq_true_iff.mpr ⟨listed_iff.mpr ⟨p,member⟩,rfl⟩) xs

theorem recognition {p : Part} (member : n ∈ entries p) (off : c.annexB = false) :
    Nonempty (Parse c n args ts) ↔ Nonempty (Goal c n args ts) := by
  constructor
  · rintro ⟨d⟩
    obtain ⟨e,_⟩ := (goal_forests member off d.forest).mp ⟨d,rfl⟩
    exact ⟨e⟩
  · rintro ⟨d⟩
    obtain ⟨e,_⟩ := (goal_forests member off d.forest).mpr ⟨d,rfl⟩
    exact ⟨e⟩

end Ecma262.Grammar.Summary
