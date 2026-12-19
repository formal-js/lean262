module

public import Ecma262.Runtime.EnvironmentRecords
public import Ecma262.Runtime.Destructuring
public import Ecma262.Runtime.LiteralObjects.IdentifierParse
public import Ecma262.Runtime.LiteralBounds.Conversion

@[expose] public section

namespace Ecma262.Runtime.IdentifierReference
open Grammar EnvironmentRecords Syntax

variable {δ : Dispatch} {h after : Heap} {tree : Node} {c : Config} {s : JSString}
    {out : Outcome Operand} {ps : Source} {units : Units} {r : Realm}

/-- Abrupt resolutions propagate. A normal result remains a reference
until an enclosing evaluation calls GetValue. -/
def lift : Outcome Reference → Outcome Operand
  | .ok ref => .ok (.ref ref)
  | .error err => .error err

theorem available (strict : Bool) (value : fromUnits units = some s) :
    identifierExpr strict units =
      {code := .identifier s strict,
       target := identifierTarget strict s,identifier := some s,isIdentifierRef := true} := by
  unfold fromUnits at value
  split at value
  · rename_i fit
    rw [identifierExpr,dite_eq_left fit,Option.some.inj value]
  · contradiction

theorem resolved (strict : Bool) :
    Runs δ h ((identifierExpr strict units).eval r) after out ↔
      ∃ s, fromUnits units = some s ∧ ∃ ctx id result,
        h.contexts.head? = some ctx ∧ ctx.lexical = some id ∧
        Lookup δ ctx.realm s strict h (some id) after result ∧ out = lift result := by
  cases value : fromUnits units with
  | none =>
    have large : ¬units.length < 2^53 := by
      intro ok
      simp [fromUnits,ok] at value
    rw [identifierExpr,dite_eq_right large]
    exact ⟨fun run => False.elim (no_required run),by simp⟩
  | some name =>
    rw [available strict value]
    change Runs δ h (Program.bind (resolveBinding name strict)
      (fun ref => Program.done (.ref ref))) after out ↔ _
    rw [Conventions.question_iff]
    constructor
    · rintro (⟨mid,ref,read,last⟩|⟨err,read,rfl⟩)
      · cases last
        obtain ⟨ctx,id,here,env,ok⟩ := resolve_iff.mp read
        exact ⟨name,rfl,ctx,id,_,here,env,ok,rfl⟩
      · obtain ⟨ctx,id,here,env,ok⟩ := resolve_iff.mp read
        exact ⟨name,rfl,ctx,id,_,here,env,ok,rfl⟩
    · rintro ⟨_,eq,ctx,id,result,here,env,ok,rfl⟩
      cases eq
      have run : Runs δ h (resolveBinding name strict) after result :=
        resolve_iff.mpr ⟨ctx,id,here,env,ok⟩
      cases result with
      | ok ref => exact .inl ⟨_,_,run,.done⟩
      | error err => exact .inr ⟨_,run,rfl⟩

theorem translates (valid : validIdentifier c.strict c.moduleGoal tree = true)
    (decoded : identifierCodePoints tree = some ps) :
    identifier c tree = .ok (.expression (identifierExpr c.strict (ps.flatMap UTF16.encode))) := by
  rw [identifier,valid]
  simp [decoded]; rfl

theorem translation (r : Realm) (legacy : Bool) {span : Grammar.Stream} {env : Env}
    {children : List Node} (shape : tree = .production .IdentifierReference span env children)
    (ready : runtimeCoversReady tree = true)
    (valid : validIdentifier c.strict c.moduleGoal tree = true)
    (decoded : identifierCodePoints tree = some ps) :
    translate r c legacy tree =
      .ok (.expression (identifierExpr c.strict (ps.flatMap UTF16.encode))) := by
  rw [translate,ready,←translates valid decoded,shape]
  rfl

theorem unavailable (strict : Bool) (large : 2^53 ≤ units.length) :
    ¬ Runs δ h ((identifierExpr strict units).eval r) after out := by
  rw [resolved]
  rintro ⟨s,fit,_⟩
  exact (Nat.not_lt.mpr large) ((LiteralBounds.units_iff _).mp ⟨s,fit⟩)

theorem assignment_stops (r : Realm) (strict : Bool) (rhs : AssignmentRhs) (large : 2^53 ≤ units.length)
    {answer : Outcome Value} :
    ¬ Runs δ h (assign r ((identifierExpr strict units).eval r) false none rhs)
      after answer := by
  intro run
  rcases Conventions.question_iff.mp run with ⟨_,_,lhs,_⟩|⟨_,lhs,_⟩ <;>
    exact unavailable strict large lhs

theorem strict_delete (large : 2^53 ≤ units.length) :
    prefixExpr {strict := true} .UnaryExpression [100,101,108,101,116,101]
      (identifierExpr true units) = .error .syntaxError := by
  rw [identifierExpr,dite_eq_right (Nat.not_lt.mpr large)]
  rfl

theorem assignment_shorthand (strict : Bool) (init : Option IR.Code)
    (large : 2^53 ≤ units.length) :
    Destructuring.assignmentShorthand (identifierExpr strict units) init =
      .ok (.properties [.mk .unavailable
        (.mk (Destructuring.expressionTarget (identifierExpr strict units)) init)]) := by
  rw [identifierExpr,dite_eq_right (Nat.not_lt.mpr large)]
  rfl

theorem shorthand (c : Config) (large : 2^53 ≤ units.length) :
    LiteralObjects.production c .PropertyDefinition
      [.expression (identifierExpr c.strict units)] =
        .ok (.literal (.definition (.oversizedShorthand ⟨units,large⟩))) := by
  rw [identifierExpr,dite_eq_right (Nat.not_lt.mpr large)]
  rfl

end Ecma262.Runtime.IdentifierReference
