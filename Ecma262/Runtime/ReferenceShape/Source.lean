module

public import Ecma262.Grammar.IdentifierEarlyAudit
public import Ecma262.Runtime.ReferenceShape
public import Ecma262.Runtime.ExpressionCoverage.Total.Modules

@[expose] public section

namespace Ecma262.Runtime.ReferenceShape
open Grammar ScriptSyntax ExpressionCoverage SourceCode StrictMode AnnexC
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {path : List Nat}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

structure Evidence (ctx : Context) (x : Node) : Prop where
  input : Input ctx .LeftHandSideExpression x
  typed : Typed ctx x

theorem module_evidence (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (.production .LeftHandSideExpression ts ρ xs)) :
    Evidence (ModuleCoverage.Expressions.context r opts)
      (.production .LeftHandSideExpression ts ρ xs) := by
  have p := ModuleCoverage.Expressions.input ok found
  have site : FunctionLists.Nested.Site (ModuleCoverage.Expressions.context r opts) n :=
    FunctionLists.Nested.moduleSite (path := []) ok rfl ModuleCoverage.Operands.aligned
  have h := ModuleCoverage.Operands.supply ok (Total.expressionCoverage site) _ ⟨_,found⟩
  exact ⟨p,h.typed (by decide) (by decide) p⟩

/-- A path already strict from a non-strict origin enters a strict
region even when the initial arrow parameter flag is varied. -/
theorem forces (found : occurrence n path = some x)
    (on : atPath false n path = some true) : Directive.Enters n x := by
  refine ⟨_,found,?_⟩
  rintro (_|_) (_|_)
  · exact on
  · cases path with
    | nil => exact on
    | cons i path =>
      cases slot : n.children[i]? <;> simp [occurrence,slot] at found
      rename_i child
      simp [atPath,slot,childStrict] at on ⊢
      cases h : (child.symbol == some NT.ArrowFormalParameters)
      · simpa only [Bool.or_false] using on
      · simp only [Bool.or_true]
        exact inherited found _
  · exact inherited found _
  · exact inherited found _

/-- A pending directive can reach only an AsyncArrowHead. Thus the
complete mode state needed at a left-hand side is its strictness bit. -/
theorem rebase {a b s : Bool}
    (found : occurrence n path = some (.production .LeftHandSideExpression ts ρ xs))
    (pending : b = true → n.symbol = some .AsyncArrowHead)
    (query : atPath a n path b = some s) (rest : List Nat) :
    atPath a n (path ++ rest) b = atPath s (.production .LeftHandSideExpression ts ρ xs) rest := by
  induction path generalizing n a b with
  | nil =>
    cases found
    cases b
    · have eq : a = s := by
        cases a <;> exact Option.some.inj query
      cases eq
      rfl
    · cases pending rfl
  | cons i path ih =>
    cases slot : n.children[i]? <;> simp [occurrence,slot] at found
    simp only [atPath,slot,List.cons_append] at query ⊢
    refine ih found ?_ query
    intro active
    split at active
    · contradiction
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp active).1).2

def contextAt (r : Realm) (opts : Options) (n : Node) (s : Bool) : Context :=
  { script r opts n with cfg := { (script r opts n).cfg with strict := s } }

theorem script_evidence (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path = some (.production .LeftHandSideExpression ts ρ xs))
    (query : atPath (scriptIsStrict n) n path = some s) :
    Evidence (contextAt r opts n s) (.production .LeftHandSideExpression ts ρ xs) := by
  have p : Input (contextAt r opts n s) .LeftHandSideExpression
      (.production .LeftHandSideExpression ts ρ xs) := by
    refine ⟨ModuleCoverage.Expressions.retained ok.parsed found,complete_at ok.parsed.complete found,?_⟩
    intro suffix y strict occ here
    have passes := ok.errors
    unfold check checkMode at passes
    have checked := ((sequence_ok _ _).mp passes).1
    have complete := ok.parsed.complete
    have stable := Supplemental.normalize_complete complete
    unfold checkTreeMode at checked
    simp only [stable,complete,ite_true,sequence_ok] at checked
    have expr := checked.1
    unfold ExpressionErrors.check at expr
    simp only [stable,complete,ite_true] at expr
    have initial : (Entry.script.origin.initial n ||
        (Entry.script.config (sourceFeatures r opts)).moduleGoal || hasUseStrictDirective n) =
        scriptIsStrict n := by
      simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
    simp only [initial] at expr
    have test := checked_at expr (occurrence_append found occ)
      ((rebase found (by simp) query suffix).trans here)
    split at test
    next good => exact ⟨good,test⟩
    next => contradiction
  refine ⟨p,?_⟩
  have cover := Total.expressionCoverage (FunctionLists.Nested.rootScript ok)
  by_cases same : s = scriptIsStrict n
  · cases same
    exact (Script.supply ok cover _ ⟨_,found⟩).typed (by decide) (by decide) p
  have loose : scriptIsStrict n = false := by
    cases m : scriptIsStrict n
    · rfl
    rw [m,inherited found false] at query
    exact False.elim (same ((Option.some.inj query).symm.trans m.symm))
  rw [loose] at same query
  cases s
  · contradiction
  exact Left.typed p (by decide) (Script.strict_support ok cover (forces found query)).optional

/-- Every occurrence is translated, for any compiler address. In a
direct assignment the address and tail flag have no effect on the name.
The converse rules out even parenthesized identifier references. -/
theorem Evidence.compiles {ctx : Context} (ev : Evidence ctx x)
    (addr : List Nat) (tail : Bool) :
    ∃ e, LoopAudit.compile ctx.realm ctx.opts x addr ctx.cfg tail = .ok (.expr e) ∧
      (∀ s, e.assignedName = some s ↔ ∃ y, Direct ctx x y ∧ identifierStringValue y = some s) ∧
      (∀ y, Direct ctx x y → e.assignedName = identifierStringValue y) ∧
      (e.isIdentifierRef = true ↔ ∃ y, Direct ctx x y) := by
  obtain ⟨e,result,m⟩ := ev.typed addr tail
  exact ⟨e,result,fun _ => name_iff ev.input ev.typed result,fun _ d => d.name result,
    m.identifier ▸ direct_iff ev.input⟩

theorem script_occurrence (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path = some (.production .LeftHandSideExpression ts ρ xs)) :
    ∃ s, isStrict Entry.script.origin n path = some s ∧
      Evidence (contextAt r opts n s) (.production .LeftHandSideExpression ts ρ xs) := by
  obtain ⟨s,query⟩ := Classes.mode_at found (scriptIsStrict n) false
  refine ⟨s,?_,script_evidence ok found query⟩
  simpa [isStrict,Entry.origin,StrictOrigin.initial,scriptIsStrict] using query

/-- The binding lookup and the inferred function name use precisely
the same String. Its size bound follows from the early errors, including
for escapes and non-BMP spellings. -/
theorem Direct.binding {ctx : Context} {y : Node} (d : Direct ctx x y)
    {addr : List Nat} {tail : Bool} {e : Syntax.Expr}
    (compiled : LoopAudit.compile ctx.realm ctx.opts x addr ctx.cfg tail = .ok (.expr e)) :
    ∃ ps s, identifierCodePoints y = some ps ∧ identifierStringValue y = some s ∧
      s.val = ps.flatMap UTF16.encode ∧ e.assignedName = some s ∧
      e.eval ctx.realm = (do return .ref (← resolveBinding s ctx.cfg.strict)) := by
  obtain ⟨us,σ,zs,rfl⟩ := d.checked.shape
  have v := IdentifierEarlyAudit.Valid.from_primary (nt := .IdentifierReference)
    (by decide) d.checked.valid.here.2
  obtain ⟨ps,decoded,_,fits⟩ := v.spelling
  let s : JSString := ⟨_,fits⟩
  have sv : identifierStringValue (.production .IdentifierReference us σ zs) = some s :=
    (IdentifierNames.string_iff decoded).mpr rfl
  refine ⟨ps,s,decoded,sv,rfl,(d.name compiled).trans sv,?_⟩
  obtain ⟨qs,also,base⟩ := Atoms.identifier_program d.checked
  cases Option.some.inj (also.symm.trans decoded)
  have wrapped := d.lift base addr tail
  rw [compiled] at wrapped
  cases wrapped
  rw [Syntax.identifierExpr,dite_eq_left fits]
  rfl

theorem Evidence.named_iff {ctx : Context} (ev : Evidence ctx x)
    {addr : List Nat} {tail : Bool} {e : Syntax.Expr}
    (compiled : LoopAudit.compile ctx.realm ctx.opts x addr ctx.cfg tail = .ok (.expr e)) :
    e.assignedName.isSome = true ↔ isIdentifierRef x = true := by
  rw [direct_iff ev.input]
  constructor
  · intro hit
    obtain ⟨s,eq⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨y,d,_⟩ := (name_iff ev.input ev.typed compiled).mp eq
    exact ⟨y,d⟩
  · rintro ⟨_,d⟩
    obtain ⟨_,_,_,_,_,named,_⟩ := d.binding compiled
    rw [named]; rfl

end Ecma262.Runtime.ReferenceShape
