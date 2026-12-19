module

public import Ecma262.Grammar.TokenAudit.FastString.Scan
public import Ecma262.Grammar.TokenAudit.FastString.Unicode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {c : Config} {p q : CodePoint} {src rest : Source} {n : Nat}

theorem has_width (quote : Quote q) (h : lexical c (charNT q) (92::p::src) rest) :
    ∃ n, extraWidth p src = some n := by
  rw [extraWidth]
  split
  · split <;> exact ⟨_,rfl⟩
  split
  · subst p; exact ⟨_,hex_present quote h⟩
  split
  · subst p
    obtain ⟨_,_,ok⟩ := unicode_span ((u_iff quote).mp h)
    exact ⟨_,ok⟩
  · exact ⟨_,rfl⟩

theorem starts (read : lexical c .StringLiteral src rest) :
    ∃ q tail, src = q::tail ∧ Quote q ∧ Body c q tail rest := by
  have h := read
  rw [TriviaAudit.alternatives (show productions c .StringLiteral = rulesStringLiteral from rfl)] at h
  rcases h with d|d <;> obtain ⟨_,first,_⟩ := (TriviaAudit.seq _).mp d
  · cases (TriviaAudit.fixed [34]).mp first
    exact ⟨_,_,rfl,.inl rfl,(string_iff (.inl rfl)).mp read⟩
  · cases (TriviaAudit.fixed [39]).mp first
    exact ⟨_,_,rfl,.inr rfl,(string_iff (.inr rfl)).mp read⟩

private theorem lone_slash (quote : Quote q) (h : Body c q [92] rest) : False := by
  obtain ⟨part,h⟩ := TriviaAudit.suffix h
  have ne : (92 : CodePoint) ≠ q := by rcases quote with rfl|rfl <;> decide
  cases part with
  | nil => exact ne (List.cons.inj h).1
  | cons x xs =>
    have size := congrArg List.length h
    simp at size

/-- Every genuine StringLiteral derivation is covered: the scanner
consumes the same spelling, including the correct escape boundaries,
and leaves the same suffix. This direction rules out false negatives. -/
theorem complete {src : Source} (quote : Quote q) (h : Body c q src rest) (i : Nat) :
    ∃ n, scan q src i = some (n,rest) := by
  cases src with
  | nil =>
    obtain ⟨part,bad⟩ := TriviaAudit.suffix h
    simp at bad
  | cons p tail =>
    rw [scan,loop.eq_def]
    dsimp only
    have casesBody := (body quote).mp h
    split
    · subst p
      have plain : q ≠ 92 := by rcases quote with rfl|rfl <;> decide
      rcases casesBody with eq|⟨_,first,_⟩
      · cases eq;exact ⟨_,rfl⟩
      · exact ((bare quote plain).mp first).1 rfl |>.elim
    rename_i diff
    obtain ⟨mid,first,later⟩ := casesBody.resolve_left (fun eq => diff (List.cons.inj eq).1)
    by_cases slash : p = 92
    · subst p
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      cases tail with
      | nil => exact (lone_slash quote h).elim
      | cons a more =>
        obtain ⟨k,eq⟩ := has_width quote first
        dsimp only
        rw [eq]
        dsimp only
        obtain ⟨part,next,rfl,rfl,exactly⟩ := width (c := c) quote eq
        cases (exactly mid).mp first
        rw [consume]
        exact complete quote later _
    · obtain ⟨_,lf,cr,rfl⟩ := (bare quote slash).mp first
      rw [ite_eq_right (not_or_intro lf cr),ite_eq_left slash]
      exact complete quote later (i+1)
termination_by src.length
decreasing_by all_goals subst_vars; simp <;> omega

end Ecma262.Grammar.TokenAudit.FastString
