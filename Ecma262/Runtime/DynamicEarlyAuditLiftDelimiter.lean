module

public import Ecma262.Runtime.DynamicEarlyAuditDelimiter
public import Ecma262.Runtime.DynamicEarlyAuditShape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Delimiter
open Grammar ASI LexicalAudit SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem alternatives_eq {alts : List (List Look)} (ok : alts.all safeLook)
    (close : Closing t) (xs old new : Grammar.Stream) :
    alts.any (fun a => ahead a (xs ++ t :: old)) =
      alts.any (fun a => ahead a (xs ++ t :: new)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro a
  exact and_congr_right fun mem => by
    rw [ahead_drop (List.all_eq_true.mp ok a mem) close,ahead_drop (List.all_eq_true.mp ok a mem) close]

/-- Replacing the suffix beyond the same closing delimiter preserves
every earlier syntactic derivation. In particular, a no-LT check that
falls *at* the edge still sees exactly the same first token and trivia. -/
theorem replace (d : Derivation c (productions c) env body ts rest)
    (ok : body.all safe = true) (close : Closing t) (cut : rest = before ++ t :: old)
    (new : Grammar.Stream) :
    ∃ start, ∃ d' : Derivation c (productions c) env body (start ++ t :: new) (before ++ t :: new),
      ts = start ++ t :: old ∧ d'.forest = d.forest ∧ ∀ r, roles r d' = roles r d := by
  induction d generalizing before with
  | done => exact ⟨_,.done,cut,rfl,fun _ => rfl⟩
  | chars | char => contradiction
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨start,d',eq,f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2 cut
    exact ⟨x :: start,.word text d',congrArg (x :: ·) eq,by simp only [Derivation.forest,f],
      fun r => by simp only [roles,rs]⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨start,d',eq,f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2 cut
    exact ⟨x :: start,.token lex d',congrArg (x :: ·) eq,by simp only [Derivation.forest,f],
      fun r => by simp only [roles,rs]⟩
  | noLT h next ih =>
    obtain ⟨start,d',eq,f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2 cut
    have line : sameLine (start ++ t :: new) := by
      rw [eq] at h
      cases start <;> exact h
    exact ⟨start,.noLT line d',eq,f,rs⟩
  | look h next ih =>
    obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨start,d',eq,f,rs⟩ := ih more cut
    rw [eq,alternatives_eq valid close start old new] at h
    exact ⟨start,.look h d',eq,f,rs⟩
  | skip next ih =>
    obtain ⟨start,d',eq,f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2 cut
    exact ⟨start,.skip d',eq,f,rs⟩
  | take next ih =>
    obtain ⟨start,d',eq,f,rs⟩ := ih ok cut
    exact ⟨start,.take d',eq,f,rs⟩
  | @call nt row ρ args part tail body rest member enabled sub check next inner later =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨start,tail',eq,f,g⟩ := later more cut
    have nested := inner (rule syn member) eq
    have same : ∃ d' : Derivation c (productions c) (bindArgs c ρ args) row.rhs
        (part ++ (start ++ t :: new)) (start ++ t :: new),
        d'.forest = sub.forest ∧ ∀ r, roles r d' = roles r sub := by
      rw [← List.append_assoc]
      obtain ⟨s,sub',eq2,f2,g2⟩ := nested
      have sEq : s = part ++ start := List.append_cancel_right (eq2.symm.trans (by rw [eq,List.append_assoc]))
      subst s
      exact ⟨sub',f2,g2⟩
    obtain ⟨sub',f2,g2⟩ := same
    refine ⟨part ++ start,?_⟩
    rw [List.append_assoc]
    exact ⟨.call member enabled sub' check tail',by rw [eq,List.append_assoc],
      by simp only [Derivation.forest,f2,f],fun r => by simp only [roles,g2,g]⟩

theorem transport (syn : syntactic nt = true)
    (lic : Licensed c nt env tokens (t :: old) children)
    (close : Closing t) (new : Grammar.Stream) :
    Licensed c nt env tokens (t :: new) children := by
  obtain ⟨row,mem,enabled,check,d,rfl⟩ := lic
  obtain ⟨start,d',eq,f,_⟩ := replace d (rule syn mem) close (before := []) rfl new
  have same := List.append_cancel_right eq
  subst start
  exact ⟨row,mem,enabled,check,d',f⟩

end Ecma262.Runtime.DynamicEarlyAudit.Delimiter
