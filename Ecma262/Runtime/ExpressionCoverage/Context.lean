module

public import Ecma262.Runtime.StatementAudit.BodyLayout
public import Ecma262.Runtime.StatementAudit.BindingsGrammar
public import Ecma262.Runtime.SyntaxCoverage

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax LoopAudit StatementAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Grammar configuration and compilation configuration need not
coincide. In particular a script directive can impose strict mode
after the original syntactic parse has taken place. -/
structure Context where
  realm : Realm
  opts : Options
  grammar : Config
  cfg : Config

def Context.web (ctx : Context) := ctx.realm.browser || ctx.opts.legacyCallTargets

def Context.expression (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ e, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e)

def Context.localCheck (ctx : Context) (strict : Bool) (x : Node) :=
  validExpressionNode strict ctx.cfg.moduleGoal ctx.web x = true ∧
  ExpressionErrors.checkPrimary strict ctx.cfg.moduleGoal false x = .ok ()

structure Valid (ctx : Context) (x : Node) : Prop where
  complete : fullyRefined x = true
  every : ∀ path y strict, occurrence x path = some y →
    atPath ctx.cfg.strict x path = some strict → ctx.localCheck strict y

variable {ctx : Context} {x y root : Node} {nt : NT} {path : List Nat}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

theorem complete_child (good : fullyRefined x = true) (mem : y ∈ x.children) :
    fullyRefined y = true := Ecma262.Runtime.SourceTranslation.sub_ready good mem

theorem complete_at (good : fullyRefined root = true) (found : occurrence root path = some x) :
    fullyRefined x = true := by
  induction path generalizing root with
  | nil => cases found; exact good
  | cons i path ih =>
    cases pos : root.children[i]? <;> simp [occurrence,pos] at found
    exact ih (complete_child good (List.mem_of_getElem? pos)) found

theorem Valid.here (ok : Valid ctx x) : ctx.localCheck (mode ctx.cfg.strict x) x :=
  ok.every [] _ _ rfl rfl

theorem Valid.child (ok : Valid ctx x) (mem : y ∈ x.children)
    (keep : ∀ rest, atPath (mode ctx.cfg.strict x || childStrict false x y) y rest
      (if mode ctx.cfg.strict x then false else pendingArrow x y) = atPath ctx.cfg.strict y rest) :
    Valid ctx y := by
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨complete_child ok.complete mem,?_⟩
  intro path z strict occ query
  exact ok.every (i::path) _ _ (by simp [occurrence,found,occ]) (by
    simp only [atPath,found]; exact (keep path).trans query)

theorem occurrence_append (outer : occurrence root path = some x)
    (inner : occurrence x suffix = some y) : occurrence root (path ++ suffix) = some y := by
  induction path generalizing root with
  | nil => cases outer; exact inner
  | cons i path ih =>
    cases pos : root.children[i]? <;> simp [occurrence,pos] at outer ⊢
    exact ih outer

def script (r : Realm) (opts : Options) (n : Node) : Context :=
  ⟨r,opts,base r,config r (base r) n⟩

theorem valid_script (ok : Accepted .script (sourceFeatures r opts) src root)
    (found : occurrence root path.reverse = some x) (inheritMode : Inherit root path x) :
    Valid (script r opts root) x := by
  refine ⟨complete_at ok.parsed.complete found,?_⟩
  intro suffix y strict occ query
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
  have initial : (Entry.script.origin.initial root ||
      (Entry.script.config (sourceFeatures r opts)).moduleGoal || hasUseStrictDirective root) =
      scriptIsStrict root := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  simp only [initial] at expr
  have here := checked_at expr (occurrence_append found occ)
    ((inheritMode (scriptIsStrict root) suffix).trans query)
  split at here
  next good => exact ⟨good,here⟩
  next => contradiction

end Ecma262.Runtime.ExpressionCoverage
