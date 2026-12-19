module

public import Ecma262.RegExp.Reader.Escape.EscapedRewritePriority

@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {c : Config} {nt : NT} {ts us part rest : Grammar.Stream} {r : Rule}
    {ρ : Env} {body : List Atom}

def safeAtom : Atom → Bool
  | .chars _ | .char _ => true
  | .call n _ => UnicodeDisplay.role n != .unknown
  | .opt a => safeAtom a
  | .look _ alts => alts.all fun row => row.all safeLook
  | _ => false

/-- Includes the double-punctuator lookaheads in UnicodeSets mode
and both decimal-escape lookaheads. -/
theorem safe_rule (main : (c.annexB && !c.unicodePattern) = false)
    (known : UnicodeDisplay.role nt ≠ .unknown) (mem : r ∈ productions c nt) :
    r.rhs.all safeAtom = true := by
  rw [UnicodeDisplay.main_rules main known] at mem
  have all : (productions {} nt).all (fun r => r.rhs.all safeAtom) = true := by
    unfold UnicodeDisplay.role at known
    split at known <;> first | rfl | contradiction
  exact List.all_eq_true.mp all r mem

theorem Delta.look (delta : Delta ts us) {alts : List (List Look)}
    (pass : alts.all (fun as => as.all safeLook) = true) :
    alts.any (fun as => Grammar.ahead as ts) = alts.any (fun as => Grammar.ahead as us) := by
  induction alts with
  | nil => rfl
  | cons row more ih =>
    rw [List.all_cons,Bool.and_eq_true] at pass
    rw [List.any_cons,List.any_cons,delta.ahead pass.1,ih pass.2]

/-- The syntax, exact forest and recursive priority of an unchanged
fragment survive substitution in the following text. -/
theorem replay (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (ordered : recursivelyOrdered d)
    (safe : body.all safeAtom = true) (delta : Delta rest us) :
    ∃ e : Chart.D c ρ body (d.forest.flatMap Node.span ++ us) us,
      recursivelyOrdered e ∧ e.forest = d.forest := by
  induction d generalizing us with
  | done => exact ⟨.done,trivial,rfl⟩
  | chars h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨e,o,f⟩ := ih ordered safe.2 delta
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.chars h e,o,by rw [Derivation.forest,f]⟩
  | char h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨e,o,f⟩ := ih ordered safe.2 delta
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.char h e,o,congrArg (List.cons _) f⟩
  | look h next ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨e,o,f⟩ := ih ordered safe.2 delta
    have read := delta.left (next.forest.flatMap Node.span)
    rw [next.forest_span] at read
    exact ⟨.look ((read.look safe.1).symm.trans h) e,o,f⟩
  | skip _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨e,o,f⟩ := ih ordered safe.2 delta
    exact ⟨.skip e,o,f⟩
  | take _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨e,o,f⟩ := ih ordered (by rw [List.all_cons,Bool.and_eq_true];exact safe) delta
    exact ⟨.take e,o,f⟩
  | @call nt r env args piece _ _ _ mem on sub guard tail left right =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    have known : UnicodeDisplay.role nt ≠ .unknown := by
      have pass := safe.1;simpa [safeAtom] using pass
    obtain ⟨prior,inside,after⟩ := ordered
    obtain ⟨x,xo,xf⟩ := right after safe.2 delta
    have step := delta.left (tail.forest.flatMap Node.span)
    rw [tail.forest_span] at step
    have first := left inside (safe_rule main known mem) step
    rw [List.append_cancel_right sub.forest_span] at first
    obtain ⟨y,yo,yf⟩ := first
    rw [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    refine ⟨.call (ts := tail.forest.flatMap Node.span ++ us) (part := piece) mem on y guard x,?_,?_⟩
    · exact ⟨fun ranked => priority main (step.left piece) ranked (prior ranked),yo,xo⟩
    rw [Derivation.forest,yf,xf]
  | _ => rw [List.all_cons,Bool.and_eq_true] at safe;have bad := safe.1;contradiction

theorem replay_part (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body (part ++ rest) rest) (ordered : recursivelyOrdered d)
    (safe : body.all safeAtom = true) (delta : Delta rest us) :
    ∃ e : Chart.D c ρ body (part ++ us) us, recursivelyOrdered e ∧ e.forest = d.forest := by
  have moved := replay main d ordered safe delta
  rwa [List.append_cancel_right d.forest_span] at moved

end Ecma262.RegExp.Reader.EscapedRewrite
