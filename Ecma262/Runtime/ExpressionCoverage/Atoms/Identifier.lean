module

public import Ecma262.Runtime.ExpressionCoverage.Typed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Atoms
open Grammar ASI StrictMode ScriptSyntax LoopAudit StatementAudit.Bindings

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {c : Config} {x y : Node} {ps : Source} {ts : Grammar.Stream}
  {t : Token} {ρ : Env} {xs : List Node}

/-- Comparisons with an ASCII name can be made before UTF-16 encoding.
The statement does not require every code point to be a scalar value. -/
theorem ascii_name (ps : Source) (us : Units) (low : ∀ u ∈ us, u.val < 128) :
    ps.flatMap UTF16.encode = us ↔ ps.map Fin.val = us.map Fin.val := by
  induction ps generalizing us with
  | nil => cases us <;> simp
  | cons p ps ih =>
    rw [List.flatMap_cons,UTF16.encode]
    cases us with
    | nil => split <;> simp
    | cons u us =>
      have small := low u (.head _)
      have rest := ih us (fun _ m => low _ (.tail _ m))
      split
      · simp [Fin.ext_iff,rest]
      · simp only [List.cons_append,List.nil_append,List.cons.injEq,Fin.ext_iff,List.map_cons]
        omega

def restricted (ps : Source) :=
  ps.map Fin.val == [101,118,97,108] || ps.map Fin.val == [97,114,103,117,109,101,110,116,115]

theorem identifier_target (strict : Bool) (ps : Source) :
    (Syntax.identifierExpr strict (ps.flatMap UTF16.encode)).target =
      (if strict && restricted ps then .invalid else .simple) := by
  have ev : ps.flatMap UTF16.encode = (lit "eval").val ↔ ps.map Fin.val = [101,118,97,108] :=
    ascii_name _ ([101,118,97,108] : Units) (by simp <;> decide)
  have args : ps.flatMap UTF16.encode = (lit "arguments").val ↔
      ps.map Fin.val = [97,114,103,117,109,101,110,116,115] := ascii_name _ ([97,114,103,117,109,101,110,116,115] : Units)
      (by simp <;> decide)
  unfold Syntax.identifierExpr
  split
  · simp [Syntax.identifierTarget,restricted,args,ev,or_comm,Bool.and_comm]
  · rename_i big
    have wrong (s : JSString) : ps.flatMap UTF16.encode ≠ s.val := fun h => big (h.symm ▸ s.property)
    simp [restricted,mt ev.mpr (wrong _),mt args.mpr (wrong _)]

/-- Even before enforcing actual ASI marks, the two keyword alternatives
can only retain their own spelling or have an empty restored span. -/
private def KeywordSafe (x : Node) :=
  ∀ u, x.children = [.terminal u] → ∀ ps, identifierCodePoints x = some ps → restricted ps = false

private theorem word_safe {word : List Nat}
    (valid : word = [121,105,101,108,100] ∨ word = [97,119,97,105,116])
    (eq : t.text.map Fin.val = word) (ms : List Bool) :
    KeywordSafe (.production .IdentifierReference (written ms [t]) ρ [.terminal [t]]) := by
  intro _ _ ps dec
  change (spelling (written ms [t])).mapM asPoint = some ps at dec
  have cases' : written ms [t] = [] ∨ written ms [t] = [t] := by
    cases ms with
    | nil => exact .inr rfl
    | cons b rest => cases b <;> cases rest <;> first | exact .inl rfl | exact .inr rfl
  rcases cases' with e|e
  · rw [e] at dec; cases dec; rfl
  · have same : spelling [t] = word := by simp [spelling,eq]
    rw [e,same] at dec
    rcases valid with rfl|rfl <;> cases dec <;> rfl

private theorem word_restore (step : Refines c (.production .IdentifierReference ts ρ [.terminal [t]]) y)
    (span : ts = [t]) (valid : t.text.map Fin.val = [121,105,101,108,100] ∨
      t.text.map Fin.val = [97,119,97,105,116]) (mask : List Bool) :
    KeywordSafe (restoreSpans mask y) := by
  subst ts
  generalize eq : [Node.terminal [t]] = xs at step
  cases step with
  | unchanged => cases eq; exact word_safe valid rfl mask
  | production children =>
    cases eq; cases children with
    | cons a b => cases a; cases b; exact word_safe valid rfl mask
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem non_word (step : Refines c (.production .IdentifierReference ts ρ
    [.production .Identifier us σ ys]) y) (mask : List Bool) : KeywordSafe (restoreSpans mask y) := by
  generalize eq : [Node.production .Identifier us σ ys] = xs at step
  cases step with
  | unchanged => cases eq; intro _ e; cases e
  | production children =>
    cases eq; cases children with
    | cons a b => cases b; cases a <;> intro _ e <;> cases e
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem keywords (p : Retained c .IdentifierReference x) : KeywordSafe x := by
  cases p with
  | @make _ ts rest _ _ lic step mask =>
    have span := lic.span
    obtain ⟨row,m,_,_,d,rfl⟩ := lic
    change _ ∈ rulesIdentifierReference at m
    simp only [rulesIdentifierReference,List.mem_cons,List.not_mem_nil,or_false] at m
    generalize ts ++ rest = stream at d span step
    rcases m with rfl|rfl|rfl
    · cases d with
      | call _ _ _ _ last => cases last; exact non_word step mask
    · cases d with
      | word eq last => cases last; exact word_restore step span.symm (.inl eq) mask
    · cases d with
      | word eq last => cases last; exact word_restore step span.symm (.inr eq) mask

private theorem syntax_target (strict : Bool) (safe : KeywordSafe x)
    (read : identifierCodePoints x = some ps) :
    CallAudit.targetOf (ExpressionErrors.identifierTarget strict x) =
      if strict && restricted ps then .invalid else .simple := by
  cases strict with
  | false => rw [ExpressionErrors.identifierTarget_sloppy]; rfl
  | true =>
    unfold ExpressionErrors.identifierTarget
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,Bool.true_and,read]
    split
    · rename_i u h; rw [safe u h ps read]; rfl
    · unfold restricted
      cases (ps.map Fin.val == [101,118,97,108] ||
        ps.map Fin.val == [97,114,103,117,109,101,110,116,115]) <;> rfl

theorem identifier_metadata (generated : Retained ctx.grammar .IdentifierReference x)
    (read : identifierCodePoints x = some ps) :
    Metadata ctx x (Syntax.identifierExpr ctx.cfg.strict (ps.flatMap UTF16.encode)) := by
  have target := syntax_target ctx.cfg.strict (keywords generated) read
  have form : ∃ ts ρ xs, x = .production .IdentifierReference ts ρ xs := by
    cases generated with
    | make _ step mask => cases step <;> exact ⟨_,_,_,rfl⟩
  obtain ⟨_,_,_,rfl⟩ := form
  refine ⟨(identifier_target _ ps).trans target.symm,?_,?_⟩
  all_goals unfold Syntax.identifierExpr; split <;> rfl

theorem identifier_program (p : Input ctx .IdentifierReference x) :
    ∃ ps, identifierCodePoints x = some ps ∧
      ∀ path tail, compile ctx.realm ctx.opts x path ctx.cfg tail =
        .ok (.expr (Syntax.identifierExpr ctx.cfg.strict (ps.flatMap UTF16.encode))) := by
  have checked := p.valid.here.2
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  let n := Node.production .IdentifierReference ts ρ xs
  have strictEq : mode ctx.cfg.strict n = ctx.cfg.strict := by cases ctx.cfg.strict <;> rfl
  change (if validIdentifier (mode ctx.cfg.strict n) ctx.cfg.moduleGoal n then
      if (identifierStringValue n).isSome then .ok () else .error .stringLimit
    else .error .syntaxError : ModuleResult Unit) = .ok () at checked
  rw [strictEq] at checked
  split at checked <;> try contradiction
  rename_i valid
  cases read : identifierCodePoints n with
  | none =>
    unfold validIdentifier at valid
    simp only [n] at read valid
    rw [read] at valid
    contradiction
  | some ps =>
    refine ⟨ps,rfl,fun path tail => ?_⟩
    have result : Syntax.identifier ctx.cfg n =
        .ok (.expression (Syntax.identifierExpr ctx.cfg.strict (ps.flatMap UTF16.encode))) := by
      simp only [Syntax.identifier,valid,read];rfl
    change (do return ofPart (← Syntax.identifier ctx.cfg n) : Syntax.Translation Piece) = _
    rw [result]
    rfl

theorem identifier (p : Input ctx .IdentifierReference x) : Typed ctx x := by
  obtain ⟨_,read,out⟩ := identifier_program p
  exact fun path tail => ⟨_,out path tail,identifier_metadata p.generated read⟩

end Ecma262.Runtime.ExpressionCoverage.Atoms
