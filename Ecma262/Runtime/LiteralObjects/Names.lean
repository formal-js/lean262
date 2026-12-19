module

public import Ecma262.Runtime.LiteralObjects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralObjects.Names
open Grammar

set_option maxRecDepth 4096
set_option maxHeartbeats 850000

/-- Translation of a literal name must preserve both the computed-name
flag and the requirement for a representable SV. The static comparison
with a fixed property key can be decided directly on decoded units. -/
def decodedName (u : Units) : IR.PropName :=
  match fromUnits u with
  | some s => .text s
  | none => .unavailable

def tokenName (r : Realm) (c : Config) (n : Node) : Syntax.Translation IR.PropName := do
  let part ← Syntax.token r c .StringLiteral n
  literalPropertyName [part]

def quoted (t : Token) (tree : Node) : Node := .token .StringLiteral t [tree]

def colon (k : Node) (span : Grammar.Stream) (env : Env) (rhs : Node) : Node :=
  .production .PropertyDefinition span env [
    .production .PropertyName k.span env [.production .LiteralPropertyName k.span env [k]],
    .terminal [⟨[58],false,[]⟩],rhs]

variable {r : Realm} {c : Config} {t : Token} {tree : Node} {u : Units}
    {span : Grammar.Stream} {env : Env} {children : List Node}

theorem token_units (t : Token) (decoded : stringUnits tree = some u) :
    stringUnits (quoted t tree) = some u := by
  change (do return (← [stringUnits tree].mapM id).flatten : Option Units) = _
  rw [decoded]
  simp

theorem token_valid (s : Bool) (t : Token) (tree : Node) :
    validString s (quoted t tree) = validString s tree := by
  have same (nt : NT) (other : nt ≠ .StringLiteral) :
      (quoted t tree).contains nt = tree.contains nt := by
    change ((some NT.StringLiteral == some nt) || [tree.contains nt].any id) = _
    simp [Ne.symm other]
  unfold validString
  rw [same _ (by decide),same _ (by decide)]

theorem decoded (r : Realm) (c : Config) (t : Token)
    (d : stringUnits (.production .StringLiteral span env children) = some u)
    (strict : validString c.strict (.production .StringLiteral span env children))
    (numeric : validNumeric c.strict (quoted t (.production .StringLiteral span env children))) :
    tokenName r c (quoted t (.production .StringLiteral span env children)) =
      .ok (decodedName u) := by
  let n := Node.production .StringLiteral span env children
  have valid := (token_valid c.strict t n).trans strict
  have val : literalValue r.options.roundUp c.strict (quoted t n) =
      (fromUnits u).map Value.string := by
    simp only [literalValue,quoted,n,strict,guard,↓reduceIte,stringSV,d,Option.bind_some]
    cases fromUnits u <;> rfl
  dsimp only [n] at valid val
  unfold tokenName Syntax.token
  simp only [valid,numeric,Bool.and_self,val,decodedName]
  cases h : fromUnits u with
  | some s => rfl
  | none =>
    have large : 2^53 ≤ u.length := by
      apply Nat.le_of_not_lt
      intro small
      simp [fromUnits,small] at h
    simp only [quoted,Option.map_none,d,large,↓reduceIte]
    rfl

/-- PropName is exactly SV. An unavailable SV is distinct from the
~empty~ returned by a computed property name. -/
theorem prop_name (r : Realm) (t : Token) (env : Env) (decoded : stringUnits tree = some u) :
    propName r (.production .LiteralPropertyName [t] env [quoted t tree]) =
      match fromUnits u with
      | some s => Program.done (some s)
      | none => required none := by
  change (do
    let some s := stringSV (quoted t tree) | required none
    return some s) = _
  rw [stringSV,token_units t decoded,Option.bind_some]
  cases fromUnits u <;> rfl

theorem static_key (t : Token) (span : Grammar.Stream) (env : Env) (rhs : Node)
    (decoded : stringUnits tree = some u) :
    ExpressionErrors.protoDefinition (colon (quoted t tree) span env rhs) =
      .ok (u == (lit "__proto__").val) := by
  change (do
    let some name := stringUnits (quoted t tree) | throw ModuleSyntaxError.stringLimit
    return name == (lit "__proto__").val : ModuleResult Bool) = _
  rw [token_units t decoded]
  rfl

theorem computed (u : Units) : (decodedName u).isComputed = false := by
  unfold decodedName
  cases fromUnits u <;> rfl

theorem too_large {u : Units} (large : 2^53 ≤ u.length) :
    decodedName u = .unavailable := by
  simp [decodedName,fromUnits,Nat.not_lt.mpr large]

theorem static_pair (u : Units) (expr : IR.Code) :
    staticProtoSetter (.pair (decodedName u) expr) = (u == (lit "__proto__").val) := by
  apply Bool.eq_iff_iff.mpr
  by_cases small : u.length < 2^53
  · rw [decodedName,fromUnits,dite_eq_left small]
    change ((Key.str ⟨u,small⟩ == key "__proto__") = true) ↔ _
    simp [key,Subtype.ext_iff]
  · rw [too_large (Nat.le_of_not_lt small)]
    have diff : u ≠ (lit "__proto__").val := by
      intro eq
      exact small (eq.symm ▸ (lit "__proto__").property)
    simp [staticProtoSetter,diff]

theorem agreement (t : Token) (span : Grammar.Stream) (env : Env) (rhs : Node)
    (decoded : stringUnits tree = some u) (expr : IR.Code) :
    ExpressionErrors.protoDefinition (colon (quoted t tree) span env rhs) =
      .ok (staticProtoSetter (.pair (decodedName u) expr)) := by
  rw [static_key t span env rhs decoded,static_pair]

private def admitted : {α : Type} → Command α → Prop
  | _, .resolve none => False
  | _, _ => True

private theorem admitted_step {cmd : Command α} (run : Executes δ h cmd h' out) :
    admitted cmd := by cases run <;> exact True.intro

theorem no_missing {α β : Type} {k : Outcome α → Program β} {δ : Dispatch}
    {h h' : Heap} {out : Outcome β} : ¬ Runs δ h (.step (.resolve none) k) h' out := by
  intro run
  cases run with
  | step first _ => exact admitted_step first

theorem no_evaluation (r : Realm) (obj : ObjectId) (expr : Evaluation) (named)
    (json : Bool) (large : 2^53 ≤ u.length) (δ : Dispatch) (h h' : Heap) (result : Outcome Unit) :
    ¬ Runs δ h (definePair r obj ((decodedName u).denote r) expr named json) h' result := by
  rw [too_large large]
  exact no_missing

/-- An earlier abrupt completion prevents Evaluation of every later
definition, regardless of whether a later name admits a String. -/
theorem prior_abrupt (r : Realm) (obj : ObjectId) (e : Abrupt) (later : List LiteralDefinition)
    (json : Bool) :
    propertyDefinitionEvaluation r obj (.spread (.fail e) :: later) json = .fail e := rfl

end Ecma262.Runtime.LiteralObjects.Names
