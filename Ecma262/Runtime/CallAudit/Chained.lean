module

public import Ecma262.Runtime.CallAudit.Effects
public import Ecma262.Runtime.LiteralObjects.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallAudit
open Grammar ReferenceRecords

/-- A CallExpression can supply a value or a property reference to
a further call. It cannot supply an Environment Record binding. -/
def CallResult : Operand → Prop
  | .value _ | .ref ⟨.property ..,_⟩ => True
  | _ => False

def Returns (δ : Dispatch) (program : Program α) (P : α → Prop) :=
  ∀ h final x, Runs δ h program final (.ok x) → P x

variable {δ : Dispatch} {r : Realm} {strict tail : Bool} {args : Arguments}
    {callee : Evaluation} {P : α → Prop}

private theorem bind_returns {p : Program β} {k : β → Program α}
    (next : ∀ x, Returns δ (k x) P) : Returns δ (Program.bind p k) P := by
  intro h final y run
  rcases Conventions.question_iff.mp run with ⟨_,x,_,endRun⟩|⟨_,_,bad⟩
  · exact next x _ _ _ endRun
  · cases bad

private theorem done_returns {x : α} (ok : P x) : Returns δ (.done x) P := by
  intro h final y run
  cases run
  exact ok

theorem returns_value (p : Program Value) :
    Returns δ (do return .value (← p) : Evaluation) CallResult :=
  bind_returns (fun _ => done_returns True.intro)

theorem returns_call (r : Realm) (strict tail : Bool) (callee : Evaluation) (args : Arguments) :
    Returns δ (evaluate r strict tail callee args) CallResult := by
  intro h final x ran
  change run δ _ _ _ _ at ran
  rw [run_evaluate,valueResult_iff] at ran
  obtain ⟨(_|_),_,eq⟩ := ran <;> cases eq
  trivial

/-- Covers, recursive applications, and tagged calls return values.
SuperCall and ImportCall use Syntax.result and satisfy the same property. -/
theorem tagged (r : Realm) (tag : Evaluation) (path : List Nat) (node : Node)
    (subs : List Evaluation) (tail : Bool) :
    Returns δ (do
        let site := TemplateSite.mk (← currentContext).templateRoot path
        LiteralBounds.taggedTemplate r tag site node subs tail : Evaluation) CallResult := by
  apply bind_returns
  intro ctx
  unfold LiteralBounds.taggedTemplate
  apply bind_returns
  intro operand
  apply bind_returns
  rintro ⟨fn,ref⟩
  exact returns_value _

def CallTranslation (δ : Dispatch) (r : Realm) (translation : Syntax.Translation Syntax.Part) : Prop :=
  ∃ x, translation = .ok (.expression x) ∧ Returns δ (x.eval r) CallResult

theorem array_result (items : List IR.Element) :
    CallTranslation δ r (.ok (Syntax.result (.array items))) :=
  ⟨{code := .array items},rfl,returns_value _⟩

theorem object_result (items : List IR.Property) (json : Bool) :
    CallTranslation δ r (.ok (Syntax.result (.object items json))) :=
  ⟨{code := .object items json},rfl,returns_value _⟩

theorem call_result (r : Realm) (c : Config) (legacy tail : Bool) (x : Syntax.Expr)
    (items : List IR.Arg) :
    CallTranslation δ r (Syntax.callExpr r c legacy tail x items) :=
  ⟨_,callExpr ..,returns_call _ _ _ _ _⟩

theorem named_result (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (n : JSString) :
    CallTranslation δ r (Syntax.production r c legacy .CallExpression
      [.expression x,.word [46],.name n false] tail) := by
  refine ⟨_,rfl,?_⟩
  simp only [IR.Expr.eval,IR.Code.denote,Bind.bind,Program.bind_assoc]
  apply bind_returns
  intro v
  exact done_returns True.intro

theorem computed_result (r : Realm) (c : Config) (legacy tail : Bool)
    (x y : Syntax.Expr) :
    CallTranslation δ r (Syntax.production r c legacy .CallExpression
      [.expression x,.word [91],.expression y,.word [93]] tail) := by
  refine ⟨_,rfl,?_⟩
  simp only [IR.Expr.eval,IR.Code.denote,Bind.bind,evaluatePropertyAccessWithExpressionKey,
    Program.bind_assoc]
  apply bind_returns
  intro v
  apply bind_returns
  intro key
  exact done_returns True.intro

theorem private_result (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (n : JSString) :
    CallTranslation δ r (Syntax.production r c legacy .CallExpression
      [.expression x,.word [46],.name n true] tail) := by
  refine ⟨_,rfl,?_⟩
  simp only [IR.Expr.eval,IR.Code.denote,Bind.bind,makePrivateReference,Program.bind_assoc]
  apply bind_returns
  intro v
  apply bind_returns
  intro ctx
  apply bind_returns
  intro env
  apply bind_returns
  intro name
  exact done_returns True.intro

theorem oversized_result (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (n : OversizedName) :
    CallTranslation δ r (Syntax.production r c legacy .CallExpression
      [.expression x,.word [46],.oversizedName n.val n.property] tail) := by
  refine ⟨LiteralObjects.Names.member x c.strict,rfl,?_⟩
  intro h final v run
  obtain ⟨_,_,bad⟩ := (LiteralObjects.Names.member_iff ..).mp run
  cases bad

/-- Even if the value returned by the inner call is exactly %eval%, the
recursive CallExpression Arguments rule always uses EvaluateCall. -/
theorem chained (shape : Returns δ callee CallResult) :
    run δ (evaluate r strict tail callee args) =
      valueResult (followed (run δ callee) fun source =>
        followed (valueOf δ r source) fun fn => ordinary δ fn source args tail) := by
  rw [run_evaluate,call]
  congr 1
  apply on_success
  intro h final source ok
  have valid := shape h final source ok
  rcases source with _|⟨(_|_|_),_⟩ <;> first | exact False.elim valid | rfl

end Ecma262.Runtime.CallAudit
