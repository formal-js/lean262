module

public import Ecma262.Runtime.ArrowAudit.Outer
public import Ecma262.Runtime.ArrowAudit.Suspension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
ArrowFunction and AsyncArrowFunction, draft lines 24125–24245 and
25843–25977. The compiler uses the expression at its actual path after
supplemental parsing and ASI. The lexical source, saved parameter node,
strictness, body and captured environments are all observable below.
-/

namespace Ecma262.Runtime.ArrowAudit
open Grammar ScriptSyntax ASI

variable {r initial : Realm} {opts : Options} {cfg c : Config} {path : List Nat}
    {nt : NT} {tree head params body whole : Node} {ts : Grammar.Stream} {ρ σ : Env}
    {h final : Heap} {host : Host} {policy : Option Sort.Policy}

def mode (r : Realm) (cfg : Config) : Config :=
  {cfg with strict := cfg.strict || cfg.moduleGoal, annexB := cfg.annexB || r.browser}

def Checked (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (whole head body : Node) : Prop :=
  let current := mode r cfg
  SourceCode.checkTree current {sourceFeatures r opts with annexB := current.annexB} whole = .ok () ∧
  Setup current nt head body
    (translateBody r (inner current body) opts head (0::0::0::path))
    (translateBody r (inner current body) opts body (1::0::0::path))

private theorem parsed (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (whole : Node) :
    translateExpression r opts cfg whole path = .ok p ↔
    SourceCode.checkTree (mode r cfg)
      {sourceFeatures r opts with annexB := (mode r cfg).annexB} whole = .ok () ∧
    ∃ e, translateBody r (mode r cfg) opts whole path = .ok (.expr e) ∧ e.eval r = p := by
  unfold translateExpression mode
  dsimp only
  cases SourceCode.checkTree _ _ whole with
  | error gap =>
    cases gap <;> exact iff_of_false (by intro eq; cases eq) (fun h => by cases h.1)
  | ok =>
    cases translateBody _ _ _ whole path with
    | error => exact iff_of_false (by intro eq; cases eq) (fun ⟨_,_,bad,_⟩ => by cases bad)
    | ok x =>
      cases x
      case expr =>
        constructor
        · intro eq; exact ⟨rfl,_,rfl,Except.ok.inj eq⟩
        · rintro ⟨_,_,eq,same⟩; cases eq; rw [←same]; rfl
      all_goals exact iff_of_false (by intro eq; cases eq) (fun ⟨_,_,bad,_⟩ => by cases bad)

theorem Shape.success (shape : Shape nt tree head params body)
    (done : fullyRefined (wrapper ts ρ ts σ tree)) :
    translateExpression r opts cfg (wrapper ts ρ ts σ tree) path = .ok p ↔
      Checked r opts cfg path nt (wrapper ts ρ ts σ tree) head body ∧
      p = (arrowExpression (syntaxOf (mode r cfg) (0::0::path) nt tree params body)).eval r := by
  have mid := ((Supplemental.complete_iff _).mp done).2 _ (List.mem_cons_self ..)
  have sub := ((Supplemental.complete_iff _).mp mid).2 _ (List.mem_cons_self ..)
  rw [parsed,translateBody,ready done]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,shape.wrapped sub,shape.translate sub,
    steps_success,Piece.expr.injEq]
  constructor
  · rintro ⟨check,_,⟨setup,rfl⟩,eq⟩; exact ⟨⟨check,setup⟩,eq.symm⟩
  · rintro ⟨⟨check,setup⟩,rfl⟩; exact ⟨check,_,⟨setup,rfl⟩,rfl⟩

theorem Shape.execution (shape : Shape nt tree head params body)
    (done : fullyRefined (wrapper ts ρ ts σ tree)) :
    (∃ p, translateExpression r opts cfg (wrapper ts ρ ts σ tree) path = .ok p ∧
      Runs (ecmaDispatch initial opts host policy) h p final out) ↔
    Checked r opts cfg path nt (wrapper ts ρ ts σ tree) head body ∧
      ∃ fn, Instantiated h (syntaxOf (mode r cfg) (0::0::path) nt tree params body) none final fn ∧
        out = .ok (.value (.object fn)) := by
  simp only [shape.success done]
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,run⟩
    exact ⟨ok,(evaluation _).mp run⟩
  · rintro ⟨ok,created⟩
    exact ⟨_,⟨ok,rfl⟩,(evaluation _).mpr created⟩

/-- From the primary expression parse, its checked refinements and the
actual ASI steps. This theorem quantifies over both success and failure
of translation, arbitrary host and sort choices, and every outcome.
No successful translation of the header or body is assumed. -/
theorem from_parse (parse : Parse c .Expression args ts)
    (chosen : selectsArrow (root parse))
    (inserted : Steps c .Expression args [] original ts mask (roles .other parse))
    (refined : FullyRefines c (root parse) whole) :
    ∃ nt tree head params body,
      Shape nt tree head params body ∧ tree.span = original ∧
      ∀ (r initial : Realm) (opts : Options) (cfg : Config) (path : List Nat)
        (host : Host) (policy : Option Sort.Policy) (h final : Heap) (out : Outcome Operand),
      let closureSyntax := syntaxOf (mode r cfg) (0::0::path) nt tree params body
      closureSyntax.source = sourceText original ∧
      ((∃ p, translateExpression r opts cfg (restoreSpans mask whole) path = .ok p ∧
        Runs (ecmaDispatch initial opts host policy) h p final out) ↔
        Checked r opts cfg path nt (restoreSpans mask whole) head body ∧
        ∃ fn, Instantiated h closureSyntax none final fn ∧ out = .ok (.value (.object fn))) := by
  have result := outer parse chosen refined mask
  have originalSpan := restored_root parse inserted refined.refines
  have done := (fullyRefined_restore mask whole).trans refined.complete
  generalize restoreSpans mask whole = output at result originalSpan done ⊢
  cases result with
  | arrow shape same =>
    refine ⟨_,_,_,_,_,shape,same.trans originalSpan,?_⟩
    intro r initial opts cfg path host policy h final out
    exact ⟨congrArg sourceText (same.trans originalSpan),shape.execution done⟩

/-- In particular, a suspended or abrupt result cannot be attributed to
evaluation of the arrow definition. The body is delayed until a call. -/
theorem no_abrupt (shape : Shape nt tree head params body)
    (done : fullyRefined (wrapper ts ρ ts σ tree))
    (ok : translateExpression r opts cfg (wrapper ts ρ ts σ tree) path = .ok p) :
    ¬Runs (ecmaDispatch initial opts host policy) h p final (.error err) := by
  intro run
  obtain ⟨_,_,_,eq⟩ := (shape.execution done).mp ⟨_,ok,run⟩
  contradiction

theorem no_pause (shape : Shape nt tree head params body)
    (done : fullyRefined (wrapper ts ρ ts σ tree))
    (ok : translateExpression r opts cfg (wrapper ts ρ ts σ tree) path = .ok p) :
    ¬ Suspends δ h p final point resume := by
  rw [((shape.success done).mp ok).2]
  exact expression_no_suspend _

/-- Actual dispatch immediately after instantiation. The assumptions
about retranslation use the callee's realm, captured flags and the
stored parameter node. This covers named and anonymous arrows alike. -/
theorem Shape.call (shape : Shape nt tree head params body)
    (made : Instantiated h (syntaxOf cfg path nt tree params body) name created fn) :
    ∃ ctx env, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      let slots := closure h ctx env (syntaxOf cfg path nt tree params body)
      ∀ (opts : Options) (ps : List Parameter) (program decorated : ScriptBody),
      translateBody ctx.realm (slots.config ctx.realm) opts params (0::path) = .ok (.params ps) →
      translateBody ctx.realm (slots.config ctx.realm) opts body (1::path) = .ok (.body program) →
      withLegacySites (slots.config ctx.realm) opts body (1::path) program = .ok decorated →
      ∀ (initial : Realm) (host : Host) (policy : Option Sort.Policy)
        (recv : Value) (args : List Value) (final : Heap) (out : Outcome Value),
      let δ := ecmaDispatch initial opts host policy
      Runs δ created (invoke fn (.call recv args)) final out ↔
      Runs δ created (do
        let callee ← prepareForOrdinaryCall ctx.realm fn slots none
        withContext callee (exposeThrow ctx.realm
          (evaluateFunctionBody ctx.realm fn slots ⟨ps,decorated.denote ctx.realm⟩ args))) final out := by
  obtain ⟨ctx,env,s,top,localEnv,_,live,kind,_⟩ := made.properties
  refine ⟨ctx,env,top,localEnv,?_⟩
  intro slots opts ps program decorated first second sites initial host policy recv args final out δ
  have code : compileFunction ctx.realm slots opts = .ok ⟨ps,decorated.denote ctx.realm⟩ :=
    compiled shape.bodyForm rfl first second sites
  rw [called live kind rfl code]
  rw [receiver_ignored]

end Ecma262.Runtime.ArrowAudit
