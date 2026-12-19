module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteHex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {c : Config} {nt : NT} {ts us rest : Grammar.Stream} {r : Rule}
    {ρ : Env} {body : List Atom}

private theorem unranked (main : (c.annexB && !c.unicodePattern) = false)
    (digit : digits nt = true) : orderedChoice c nt = false := by
  have not : nt ≠ .RegExpUnicodeEscapeSequence := by intro eq; subst nt; contradiction
  simp [orderedChoice,main,not]

/-- An earlier Unicode candidate has no subordinate priority or
lookahead checks. Once the consumed text is known, its parse remains
available with an arbitrary new suffix. -/
private theorem rerun (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (ok : body.all unguarded = true) (suffix : Grammar.Stream) :
    ∃ e : Chart.D c ρ body (d.forest.flatMap Node.span ++ suffix) suffix, recursivelyOrdered e := by
  induction d generalizing suffix with
  | done => exact ⟨.done,trivial⟩
  | chars h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨e,o⟩ := ih ok.2 suffix
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.chars h e,o⟩
  | @call nt _ _ _ part _ _ _ mem on sub check more ih next =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨e,o⟩ := next ok.2 suffix
    have read := ih (subrules ok.1 mem).2 (more.forest.flatMap Node.span ++ suffix)
    rw [List.append_cancel_right sub.forest_span] at read
    obtain ⟨d,p⟩ := read
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    refine ⟨.call (part := part) (ts := more.forest.flatMap Node.span ++ suffix) mem on d check e,?_⟩
    simp only [recursivelyOrdered,Priority.obeys]
    exact ⟨fun h => (Bool.noConfusion ((unranked main ok.1).symm.trans h)),p,o⟩
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok; have bad := ok.1; contradiction

theorem contender (main : (c.annexB && !c.unicodePattern) = false) (delta : Delta ts us)
    (mem : r ∈ productions c .RegExpUnicodeEscapeSequence)
    (new : Priority.contender c (Priority.eligible c) ρ us r) :
    Priority.contender c (Priority.eligible c) ρ ts r := by
  obtain ⟨on,part,rest,split,guard,d,_⟩ := new
  have eq := List.append_cancel_right (d.forest_span.trans split)
  have sealed : Opaque (d.forest.flatMap Node.span) := opacity mem d
  rw [eq] at sealed
  obtain ⟨suffix,old⟩ := delta.original sealed split.symm
  have valid : r.rhs.all unguarded = true := by
    have all : (productions c .RegExpUnicodeEscapeSequence).all
        (fun r => r.rhs.all unguarded) = true := rfl
    exact List.all_eq_true.mp all r mem
  have result := rerun main d valid suffix
  rw [eq,← old] at result
  exact ⟨on,part,suffix,old,guard,result⟩

/-- A raw delimiter becoming an escape cannot create a new earlier
alternative. In particular neither LS nor PS becomes a trailing
surrogate paired to a preceding escaped leading surrogate. -/
theorem priority (main : (c.annexB && !c.unicodePattern) = false)
    (delta : Delta ts us) (ranked : orderedChoice c nt)
    (old : Priority.eligible c ⟨nt,ρ,ts,r⟩) : Priority.eligible c ⟨nt,ρ,us,r⟩ := by
  have yes : nt = .RegExpUnicodeEscapeSequence := by simpa [orderedChoice,main] using ranked
  subst nt
  apply (Priority.eligible_iff _ _).mpr
  intro _
  obtain ⟨before,after,eq,no⟩ := (Priority.eligible_iff _ _).mp old ranked
  refine ⟨before,after,eq,fun prev early now => no prev early (contender main delta ?_ now)⟩
  exact eq.symm ▸ List.mem_append_left _ early

end Ecma262.RegExp.Reader.EscapedRewrite
