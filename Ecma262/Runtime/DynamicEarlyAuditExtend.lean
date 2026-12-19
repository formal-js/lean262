module

public import Ecma262.Runtime.DynamicEarlyAuditLift
public import Ecma262.Grammar.Chart.LexicalTotal.Rank

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar ASI SourceCode LexicalAudit Chart.LexicalTotal

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

namespace Delimiter

private def lineTest : Atom → Bool
  | .noLT => true
  | .opt a => lineTest a
  | _ => false

/-- Each line restriction has a mandatory continuation *in its own
grammar alternative*. Lookahead sequences are checked in safeLook. -/
def guarded : List Atom → Bool
  | [] => true
  | a :: more => (!lineTest a || !more.all Rank.emptyAtom) && guarded more

private def guards (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => guarded r.rhs

private theorem checked_guards (c : Config) : guards c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem guarded_rule {c : Config} {nt : NT} {r : Rule}
    (syn : syntactic nt = true) (mem : r ∈ productions c nt) : guarded r.rhs = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have all := List.all_eq_true.mp (checked_guards c) _ index
  rw [show NT.ofNat nt.ctorIdx = nt by cases nt <;> rfl] at all
  exact List.all_eq_true.mp all _ mem

/-- Every actual no-LT test in the syntax has a token to inspect in
the current derivation, so adding a line break immediately before the
external delimiter cannot change the result of such a test. -/
theorem line_internal (d : Derivation c (productions c) env body ts rest)
    (rank : body.all (Rank.allowed false)) (guard : guarded (.noLT :: body)) :
    ts ≠ [] := by
  rintro rfl
  obtain ⟨_,eq⟩ := d.suffix
  have empty := (List.append_eq_nil_iff.mp eq.symm).2
  subst rest
  have zero := Rank.zero d rank rfl
  simp [guarded,lineTest,zero] at guard

/-- Add a closing delimiter to both endpoints of a syntactic
derivation. Neither its tree nor the semicolon roles change. -/
theorem append (d : Derivation c (productions c) env body ts rest)
    (ok : body.all safe = true) (rank : body.all (Rank.allowed false) = true)
    (guard : guarded body = true) (close : Closing t) (tail : Grammar.Stream) :
    ∃ d' : Derivation c (productions c) env body (ts ++ t :: tail) (rest ++ t :: tail),
      d'.forest = d.forest ∧ ∀ r, roles r d' = roles r d := by
  induction d with
  | done => exact ⟨.done,rfl,fun _ => rfl⟩
  | chars | char => contradiction
  | word text next ih =>
    obtain ⟨d',f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    exact ⟨.word text d',by simp only [Derivation.forest,f],fun r => by simp only [roles,rs]⟩
  | token lex next _ ih =>
    obtain ⟨d',f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    exact ⟨.token lex d',by simp only [Derivation.forest,f],fun r => by simp only [roles,rs]⟩
  | @noLT ts _ _ _ line next ih =>
    have ne := line_internal next (Rank.allowed_cons.mp rank).2 guard
    have h : sameLine (ts ++ t :: tail) := by
      cases ts with
      | nil => contradiction
      | cons => exact line
    obtain ⟨d',f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    exact ⟨.noLT h d',f,rs⟩
  | look h next ih =>
    obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨d',f,rs⟩ := ih more (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    exact ⟨.look ((Ecma262.Runtime.DynamicEarlyAudit.Delimiter.any_ahead_extend valid close _ _).trans h) d',f,rs⟩
  | skip next ih =>
    obtain ⟨d',f,rs⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    exact ⟨.skip d',f,rs⟩
  | take next ih =>
    obtain ⟨d',f,rs⟩ := ih ok rank guard
    exact ⟨.take d',f,rs⟩
  | call member enabled sub check next inner later =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨next',f,g⟩ := later more (Rank.allowed_cons.mp rank).2 (Bool.and_eq_true_iff.mp guard).2
    have nested := inner (rule syn member) (Rank.bounds (lex := false) rfl member).1
      (guarded_rule syn member)
    rw [List.append_assoc] at nested ⊢
    obtain ⟨sub',f2,g2⟩ := nested
    exact ⟨.call member enabled sub' check next',by simp only [Derivation.forest,f2,f],
      fun r => by simp only [roles,g2,g]⟩

theorem extend (syn : syntactic nt = true) (d : Parse c nt args ts)
    (close : Closing t) (tail : Grammar.Stream) :
    Derives c (fun _ => false) [.call nt args] (ts ++ t :: tail) (t :: tail) := by
  have ok : [Atom.call nt args].all safe = true := by simp [safe,syn]
  obtain ⟨d',_⟩ := append d ok rfl rfl close tail
  exact ⟨d'⟩

end Delimiter

namespace RawShape

variable {c : Config} {k : DynamicKind} {out pre : Grammar.Stream} {xs : List Node}
    (s : RawShape c k out xs)

/-- The queried token can have arbitrary trivia. Its suffix need not
parse. Once the fragment parses completely, the actual next closing
punctuator has a non-restricted word path in the enclosing goal. -/
theorem right_path (d : Parse c .FormalParameters k.parameterFlags pre)
    {t : Token} (right : t.text.map Fin.val = [41]) (rest : Grammar.Stream) :
    atToken c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) t rest .other false none := by
  have param := Delimiter.extend (by rfl) d (.inl right) rest
  apply Lift.outer s
  rw [← List.append_nil pre]
  exact .prior (part := pre) (suffix := []) param (.word right)

theorem close_path (d : Parse c k.bodyGoal k.bodyFlags pre)
    {t : Token} (close : t.text.map Fin.val = [125]) (rest : Grammar.Stream) :
    atToken c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) t rest .other false none := by
  have body := Delimiter.extend (by cases k <;> rfl) d (.inr close) rest
  have lic := Delimiter.transport (by rfl) s.parameter (.inl s.rightWord)
    (s.openBrace :: (pre ++ t :: rest))
  obtain ⟨r,mem,on,check,params,_⟩ := lic
  have last : Reaches c t rest (fun _ => false) .other
      [.call k.bodyGoal k.bodyFlags,.word [125]] pre .other false none := by
    rw [← List.append_nil pre]
    exact .prior (part := pre) (suffix := []) body (.word close)
  exact Lift.outer s (.prior (part := s.params) ⟨.call mem on params check .done⟩
    (.prior (part := [s.right]) ⟨.word s.rightWord .done⟩
      (.prior (part := [s.openBrace]) ⟨.word s.openWord .done⟩ last)))

theorem allowed_right (d : Parse c .FormalParameters k.parameterFlags pre) (rest : Grammar.Stream) :
    ASI.allowed c k.expressionGoal [] (s.before.flatMap Node.span ++ pre) s.right rest :=
  ⟨_,_,_,s.right_path d s.rightWord rest⟩

theorem allowed_close (d : Parse c k.bodyGoal k.bodyFlags pre) (rest : Grammar.Stream) :
    ASI.allowed c k.expressionGoal [] (s.before.flatMap Node.span ++
      (s.params ++ s.right :: s.openBrace :: pre)) s.closeBrace rest :=
  ⟨_,_,_,s.close_path d s.closeWord rest⟩

end RawShape
end Ecma262.Runtime.DynamicEarlyAudit
