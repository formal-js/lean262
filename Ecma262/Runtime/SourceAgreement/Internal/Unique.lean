module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.CaseClause

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Internal
open Grammar ASI Localization

/-- The last local obligations from the generated grammar audit.
These refer only to immediate child kinds, parameters and widths of
licensed productions, with the right context fixed. -/
def Fixed := ∀ nt ∈ Operators.Select.remaining, Statements.Stable nt

theorem of_no_divergence (none : ∀ {c w nt}, nt ∈ Operators.Select.remaining →
    ¬Reachable.Diverges c w nt) : Fixed := by
  intro nt m c env ts rest xs ys p q
  exact Classical.byContradiction fun bad =>
    none (w := ts ++ rest) m ⟨_,_,_,_,_,⟨[],[],by simp⟩,p,q,bad⟩

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

theorem no_alternative (h : Fixed) : ¬Reachable.Alternative c w := by
  rintro ⟨nt,syn,internal,bad⟩
  exact Statements.Stable.excludes (h nt (Operators.Select.includeSite syn internal bad)) bad

/-- The derivations themselves may encode choices invisible to the
syntax tree. Their forests, including lexical subtrees, coincide. -/
theorem forests (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false)
    (p q : Derivation c (productions c) env [.call goal args] ts rest) :
    p.forest = q.forest :=
  Reachable.stable (w := ts) (no_alternative h) syn internal ⟨[],[],by simp⟩ p q

theorem roots (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) : UniqueGoal c goal args ts :=
  Tail.unique (Stable.tail (Reachable.stable (w := ts) (no_alternative h) syn internal))
    ⟨[],[],by simp⟩

theorem covers (h : Fixed) : UniqueSupplements c ts := by
  apply supplements
  rintro ⟨_,_,op,_,_,_,_,p,q,diff⟩
  exact diff (forests h (by cases op <;> rfl) (by cases op <;> rfl) p q)

/-- Parameters and configuration are unrestricted. This includes the
separate function-body and parameter parses of CreateDynamicFunction,
expression evaluation, script and module parsing and eval. -/
theorem unique (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false)
    (a : RefinedText c goal args src x) (b : RefinedText c goal args src y) : x = y := by
  cases a with
  | parsed lex p steps ref =>
    obtain ⟨q,_,_,sub,rfl⟩ := (LexicalDeterminism.fixed_stream syn lex p steps).mp b
    rw [←roots h syn internal p q] at sub
    exact congrArg (restoreSpans _) (refinement_unique ref sub (spanned_root p) (covers h))

theorem tree (h : Fixed) (p : Parsed entry f src x) (q : Parsed entry f src y) : x = y :=
  unique h (by cases entry <;> rfl) (by cases entry <;> rfl) p q

theorem agreement (h : Fixed) (entry : SourceCode.Entry) (f : SourceCode.Features) (src : Source) :
    SourceRejection.Agreement entry f src :=
  SourceRejection.unique_agreement (fun p q => tree h p q)

end Ecma262.Runtime.SourceAgreement.Internal
