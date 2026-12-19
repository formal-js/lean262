module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Overlap.Start
public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Chains ForSites Nesting

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private theorem leadingWithSemi (p : Licensed c .Expression env ts rest xs)
    (word : semi.text.map Fin.val = [59]) : Leading .Expression (ts ++ [semi]) := by
  obtain ⟨t,more,rfl,key,after⟩ := ForSites.leading p (by decide)
  refine ⟨t,_,rfl,key,?_⟩
  intro test
  cases more with
  | nil =>
    change follows (Operators.identify (spellingOf semi)) = false
    rw [spellingOf,word]; rfl
  | cons => exact after test

/-- Separation usable both for an ExpressionStatement and for the
expression and lexical alternatives at a for-loop header. No condition
on the suffix after the semicolon or the Yield parameter is needed. -/
theorem noLexical (p : Licensed c .Expression env ts xsrest xs)
    (word : semi.text.map Fin.val = [59])
    (q : Licensed c .LexicalDeclaration env' (ts ++ [semi]) rest ys)
    (awaited : env .Await = env' .Await)
    (no : ∀ a b more, ts ++ [semi] = a :: b :: more →
      a.text.map Fin.val = [108,101,116] → b.text.map Fin.val ≠ [91]) : False := by
  have key := leadingWithSemi p word
  generalize eq : ts ++ [semi] = all at key q no
  cases Overlap.lexical q with
  | constant token =>
    obtain ⟨_,_,h,start,_⟩ := key
    cases h
    rw [token] at start
    contradiction
  | binding nearKey follower =>
    obtain ⟨_,_,h,_,after⟩ := key
    cases h
    have bad := after nearKey
    exact Bool.noConfusion (bad.symm.trans follower)
  | bracket l bracket => exact no _ _ _ rfl l bracket
  | awaited on begins complete name =>
    have first := ForSites.guard p (by decide) (awaited.trans on)
    have clear := first.extend ((summary p rfl).balance) (op := semi)
      (by rw [Break,spellingOf,word];rfl) []
    exact clear _ _ _ eq begins complete name

/-- The generated expression-statement lookahead excludes exactly the
remaining possible overlap with a lexical declaration, let followed
by a left bracket. The await cover is handled before refinement. -/
theorem noOverlapAwait (p : Licensed c .ExpressionStatement env ts rest xs)
    (q : Licensed c .LexicalDeclaration env' ts rest ys)
    (awaited : env .Await = env' .Await) : False := by
  have blocked := List.any_eq_false.mp (Heads.forbidden p)
    [.word [[108,101,116]],.word [[91]]] (by decide)
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[expr,Atom.word [59]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span] at blocked q
  unfold expr at h
  cases h with
  | call _ lic more =>
    obtain ⟨semi,_,rfl,k,last⟩ := Holes.stripWord more
    cases last
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at blocked q
    apply noLexical lic k q awaited
    intro a b tail eq l bracket
    rw [eq] at blocked
    simp [ahead,l,bracket] at blocked

/-- The two branches of StatementListItem are disjoint even when the
surrounding Yield, Return and Default settings can differ. -/
theorem noDispatchOverlap (p : Licensed c .Statement env ts rest xs)
    (q : Licensed c .Declaration env' ts rest ys)
    (awaited : env .Await = env' .Await) : False := by
  obtain ⟨⟨_,h⟩,_,k⟩ := Dispatch.overlap p q
  exact noOverlapAwait h k awaited

/-- Interface for the statement-list localization proof. -/
theorem noOverlap (p : Licensed c .ExpressionStatement env ts rest xs)
    (q : Licensed c .LexicalDeclaration env' ts rest ys)
    (awaited : env .Await = env' .Await) (_yielded : env .Yield = env' .Yield) : False :=
  noOverlapAwait p q awaited

end Ecma262.Runtime.SourceAgreement.Localization.Statements
