module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Functions
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
public import Ecma262.Runtime.ExpressionCoverage.Directive.Region
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Arrow
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Methods
public import Ecma262.Runtime.ExpressionCoverage.Directive.Functions
public import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
public import Ecma262.Runtime.ExpressionCoverage.Script.Mode
public import Ecma262.Runtime.ExpressionCoverage.Functions.Returns
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Returns
public import Ecma262.Runtime.ExpressionCoverage.ObjectMethods
public import Ecma262.Runtime.ExpressionCoverage.Classes.Region
public import Ecma262.Runtime.ExpressionCoverage.Core
public import Ecma262.Runtime.ExpressionCoverage.Arrow
public import Ecma262.Runtime.ExpressionCoverage.Functions.Plain

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Script
open Grammar SourceCode StrictMode AnnexC ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node} {k : NT}

def allowed (x : Node) : Bool :=
  match x.symbol with
  | some k =>
    if Arrow.kinds.contains k then FunctionLists.arrows x
    else if Functions.kinds.contains k then FunctionLists.expression x
    else if k = .MethodDefinition then FunctionLists.methodBody x
    else if k = .ClassStaticBlock then StaticSeries.Resources.simple x
    else true
  | none => true

/-- The test examines syntax only. All mode-dependent checks come
from acceptance of the enclosing source, even for nested classes. -/
def syntaxOK (x : Node) : Bool :=
  x.fold (fun node children => allowed node && children.all id)

theorem syntax_iff : syntaxOK x = true ↔
    allowed x = true ∧ ∀ y ∈ x.children, syntaxOK y = true := by
  cases x <;> simp only [syntaxOK, Node.fold, Supplemental.fold_children, Node.children,
    List.all_map,List.all_eq_true,Function.comp_def,id_eq,Bool.and_eq_true_iff]
  all_goals simp

theorem syntax_at (test : syntaxOK n = true) (loc : Within n x) : syntaxOK x = true := by
  obtain ⟨path,found⟩ := loc
  induction path generalizing n with
  | nil => cases found; exact test
  | cons i path ih =>
    cases pos : n.children[i]? <;> simp [occurrence,pos] at found
    exact ih ((syntax_iff.mp test).2 _ (List.mem_of_getElem? pos)) found

def covers (n : Node) := syntaxOK n

theorem at_site (test : covers n = true) (loc : Within n x) : allowed x = true :=
  (syntax_iff.mp (syntax_at test loc)).1

theorem aligned : (script r opts n).cfg =
    {Entry.config .script (sourceFeatures r opts) with strict := scriptIsStrict n} := by
  simp [script,StatementAudit.config,StatementAudit.base,Entry.config,sourceFeatures,Entry.goal]

theorem methods (test : covers n = true) (loc : Within n x)
    (y : Node) (below : Below x y) (tag : y.symbol = some .MethodDefinition) :
    FunctionLists.methodBody y = true := by
  have h := at_site test (loc.trans below.position)
  unfold allowed at h
  rw [tag] at h
  exact h

theorem blocks (test : covers n = true) (loc : Within n x) : StaticSeries.Resources.Simple x := by
  intro y below tag
  have h := at_site test (loc.trans below.position)
  unfold allowed at h
  rw [tag] at h
  exact h

theorem functional {ctx : Context}
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (test : covers n = true) (loc : Within n x)
    (query : ∃ path, occurrence n path = some x ∧
      (ctx.cfg.strict = false ∨ atPath (scriptIsStrict n) n path = some ctx.cfg.strict))
    (same : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (m : k ∈ functions) (p : Input ctx k x) : Typed ctx x := by
  obtain ⟨path,found,q⟩ := query
  have h := at_site test loc
  have either : k ∈ Arrow.kinds ∨ k ∈ Functions.kinds := by
    simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp only [allowed,p.tag,List.contains_iff_mem] at h
  by_cases arrow : k ∈ Arrow.kinds
  · rw [ite_eq_left arrow] at h
    rcases q with loose|exactMode
    · exact FunctionLists.arrow_loose p arrow ok found loose same (checked_loose ok found loose same m p) s h
    · exact FunctionLists.arrow_script p arrow ok found exactMode same s h
  · have fn := either.resolve_left arrow
    rw [ite_eq_right arrow,ite_eq_left fn] at h
    rcases q with loose|exactMode
    · exact FunctionLists.loose p fn ok found loose same (checked_loose ok found loose same m p) s h
    · exact Functions.typed_script p fn ok found exactMode same (FunctionLists.operands p s
          (FunctionLists.Nested.scriptSite ok found (.inr exactMode) same) h)

end Ecma262.Runtime.ExpressionCoverage.Script
