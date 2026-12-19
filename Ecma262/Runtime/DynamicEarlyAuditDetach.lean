module

public import Ecma262.Runtime.DynamicEarlyAuditDelimiter
public import Ecma262.Runtime.SourceAgreement.Localization.Projection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Delimiter
open Grammar LexicalAudit ASI SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Cut the surrounding closing delimiter and everything after it from a
syntactic derivation. Preserve the complete forest and every ASI role. -/
theorem prune (d : Derivation c (productions c) env body ts rest)
    (ok : body.all safe = true) (close : Closing t) (cut : rest = before ++ t :: suffix) :
    ∃ start, ∃ d' : Derivation c (productions c) env body start before,
      ts = start ++ t :: suffix ∧ d'.forest = d.forest ∧ ∀ r, roles r d' = roles r d := by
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
    have line : sameLine start := by
      rw [eq] at h
      cases start
      · rfl
      · exact h
    exact ⟨start,.noLT line d',eq,f,rs⟩
  | look h next ih =>
    obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨start,d',eq,f,rs⟩ := ih more cut
    rw [eq,Ecma262.Runtime.DynamicEarlyAudit.Delimiter.any_ahead_extend valid close] at h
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
    obtain ⟨s,sub',eq2,f2,g2⟩ := inner (rule syn member) eq
    have sEq : s = part ++ start := List.append_cancel_right (eq2.symm.trans (by rw [eq,List.append_assoc]))
    subst s
    exact ⟨part ++ start,.call member enabled sub' check tail',by rw [eq,List.append_assoc],
      by simp only [Derivation.forest,f2,f],fun r => by simp only [roles,g2,g]⟩

theorem detach (syn : syntactic nt = true)
    (lic : Licensed c nt env tokens (t :: suffix) children)
    (close : Closing t) : Licensed c nt env tokens [] children := by
  obtain ⟨row,mem,enabled,check,d,rfl⟩ := lic
  obtain ⟨start,d',eq,f,_⟩ := prune d (rule syn mem) close (before := []) rfl
  have same := List.append_cancel_right eq
  subst start
  exact ⟨row,mem,enabled,check,by rw [List.append_nil]; exact ⟨d',f⟩⟩

theorem standalone (syn : syntactic nt = true)
    (lic : Licensed c nt (bindArgs c (fun _ => false) args) tokens (t :: suffix) children)
    (close : Closing t) :
    ∃ p : Parse c nt args tokens,
      root p = .production nt tokens (bindArgs c (fun _ => false) args) children := by
  obtain ⟨row,mem,enabled,check,d,eq⟩ := detach syn lic close
  have aux : ∃ p : Parse c nt args (tokens ++ []),
      root p = .production nt (tokens ++ []) (bindArgs c (fun _ => false) args) children :=
    ⟨.call mem enabled d check .done,by simp only [root,eq]⟩
  rw [List.append_nil] at aux
  exact aux

end Ecma262.Runtime.DynamicEarlyAudit.Delimiter
