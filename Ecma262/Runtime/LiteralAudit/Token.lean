module

public import Ecma262.Runtime.LiteralAudit.Grammar
public import Ecma262.Runtime.LiteralAudit.Numeric
public import Ecma262.Runtime.LiteralAudit.String

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar ScriptSyntax
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals

inductive Data
  | null
  | boolean (b : Bool)
  /-- A NumericLiteral, with the digits of a DecimalLiteral. -/
  | numeric (get : NumericText.Choice → Value) (digits : Option (List Nat))
  | quoted (units : Units)

def Data.value (choice : NumericText.Choice) : Data → Option Value
  | .null => some .null
  | .boolean b => some (.boolean b)
  | .numeric get _ => some (get choice)
  | .quoted units => (fromUnits units).map Value.string

def Data.program (choice : NumericText.Choice) : Data → Program Value
  | .null => .done .null
  | .boolean b => .done (.boolean b)
  | .numeric get _ => .done (get choice)
  | .quoted units => SourceBounds.programOf units

/-- The lowered literal. -/
def Data.code (choice : NumericText.Choice) : Data → IR.Code
  | .null => .literal .null
  | .boolean b => .literal (.boolean b)
  | .numeric get digits =>
    match digits with
    | some ds => .decimal ds
    | none => .literal (get choice)
  | .quoted units => SourceBounds.codeOf units

/-- The digits of a DecimalLiteral denote its value. -/
def Data.Coherent (choice : NumericText.Choice) : Data → Prop
  | .numeric get (some ds) => (NumericText.decimalNumber choice ds).map Value.number = some (get choice)
  | _ => True

/-- The lowered literal evaluates to its program. -/
theorem Data.code_eval (r : Realm) (d : Data)
    (coherent : d.Coherent r.options.roundUp) :
    (d.code r.options.roundUp : IR.Code).denote r =
      (do return .value (← d.program r.options.roundUp)) := by
  cases d
  case quoted units => exact SourceBounds.codeOf_eval r units
  case numeric get digits =>
    cases digits with
    | none => rfl
    | some ds =>
      simp only [Data.Coherent] at coherent
      simp only [Data.code,Data.program,IR.Code.denote]
      cases dn : NumericText.decimalNumber r.options.roundUp ds with
      | none => simp [dn] at coherent
      | some n =>
        simp only [dn,Option.map_some,Option.some.injEq] at coherent
        rw [← coherent]
  all_goals rfl

inductive Meaning (c : Config) : NT → List Nat → Data → Prop
  | null : Meaning c .NullLiteral [110,117,108,108] .null
  | yes : Meaning c .BooleanLiteral [116,114,117,101] (.boolean true)
  | no : Meaning c .BooleanLiteral [102,97,108,115,101] (.boolean false)
  | numeric {decimal : Option (List Nat)} (form : NumericMeaning ds reprOf)
      (coherent : ∀ choice, (Data.numeric reprOf decimal).Coherent choice) :
      Meaning c .NumericLiteral ds (.numeric reprOf decimal)
  | quoted (sv : StringMeaning c ds units) : Meaning c .StringLiteral ds (.quoted units)

theorem Meaning.coherent (form : Meaning c nt ds data) (choice : NumericText.Choice) :
    data.Coherent choice := by
  cases form with
  | numeric _ coherent => exact coherent choice
  | _ => trivial

/-- These four alternatives are in the draft's primary grammar and
are rejected in strict mode, independently of the Annex B switch. -/
def legacy : NT → Node → Bool
  | .NumericLiteral, n => n.contains .LegacyOctalIntegerLiteral || n.contains .NonOctalDecimalIntegerLiteral
  | .StringLiteral, n => n.contains .LegacyOctalEscapeSequence || n.contains .NonOctalDecimalEscapeSequence
  | _, _ => false

def issue (forbidden : Bool) (value : α) : Syntax.Translation α :=
  if forbidden then .error .syntaxError else .ok value

variable {nt : NT} {c cfg : Config} {t : Token} {r : Realm} {x : Node}

theorem numeric_valid (strict : Bool) :
    validNumeric strict (.token .NumericLiteral t [x]) = validNumeric strict x := by
    simp only [validNumeric,Node.contains,Node.fold,Node.foldChildren,Node.symbol,
      List.any_cons,List.any_nil,id_eq,Bool.or_false,Bool.false_or,
      show (some NT.NumericLiteral == some NT.LegacyOctalIntegerLiteral) = false from rfl,
      show (some NT.NumericLiteral == some NT.NonOctalDecimalIntegerLiteral) = false from rfl]

theorem string_valid (strict : Bool) :
    validString strict (.token .StringLiteral t [x]) = validString strict x := by
    simp only [validString,Node.contains,Node.fold,Node.foldChildren,Node.symbol,
      List.any_cons,List.any_nil,id_eq,Bool.or_false,Bool.false_or,
      show (some NT.StringLiteral == some NT.LegacyOctalEscapeSequence) = false from rfl,
      show (some NT.StringLiteral == some NT.NonOctalDecimalEscapeSequence) = false from rfl]

theorem lexical_check (member : nt ∈ kinds) (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.token nt t [x]) =
      (if strict && legacy nt x then .error .syntaxError else .ok ()) := by
  simp [kinds] at member
  rcases member with rfl|rfl|rfl|rfl
  · cases strict <;> rfl
  · cases strict <;> rfl
  · simp only [ExpressionErrors.checkPrimary,numeric_valid,
      show validNumeric strict x = (!legacy .NumericLiteral x || !strict) from rfl]
    cases strict <;> cases legacy .NumericLiteral x <;> rfl
  · simp only [ExpressionErrors.checkPrimary,string_valid,
      show validString strict x = (!legacy .StringLiteral x || !strict) from rfl]
    cases strict <;> cases legacy .StringLiteral x <;> rfl

private theorem numeric_token (p : Parse c .NumericLiteral [] (input t.text))
    (ok : numericValue r.options.roundUp (root p) = some v) :
    Syntax.token r cfg .NumericLiteral (.token .NumericLiteral t [root p]) =
      issue (cfg.strict && legacy .NumericLiteral (root p))
        (Syntax.result (Syntax.literalCode (.token .NumericLiteral t [root p]) v)) := by
  simp only [Syntax.token,literalValue,numeric_valid,number_free p cfg.strict,ok,Bool.and_true,Bool.true_and,issue]
  rw [show validNumeric cfg.strict (root p) = (!legacy .NumericLiteral (root p) || !cfg.strict) from rfl]
  cases cfg.strict <;> cases legacy .NumericLiteral (root p) <;> rfl

private theorem string_token (p : Parse c .StringLiteral [] (input t.text))
    (decoded : stringUnits (root p) = some u) :
    Syntax.token r cfg .StringLiteral (.token .StringLiteral t [root p]) =
      issue (cfg.strict && legacy .StringLiteral (root p)) (Syntax.result (SourceBounds.codeOf u)) := by
  have check : validString cfg.strict (root p) =
      !(cfg.strict && legacy .StringLiteral (root p)) := by
    change (!legacy .StringLiteral (root p) || !cfg.strict) = _
    cases cfg.strict <;> simp
  cases flag : cfg.strict && legacy .StringLiteral (root p) with
  | false =>
    rw [flag] at check
    exact SourceBounds.string_program cfg t p decoded check
  | true =>
    rw [flag] at check
    simp only [Syntax.token,SourceBounds.numeric p t cfg.strict,string_valid,check]
    rfl

/-- Every generated lexical tree has a mathematical value description.
The same description determines the result for all rounding choices and
all syntactic configurations, including strict rejection. -/
theorem token (member : nt ∈ kinds) (t : Token) (p : Parse c nt [] (input t.text)) :
    ∃ data, Meaning c nt (t.text.map Fin.val) data ∧ ∀ r cfg,
      Syntax.token r cfg nt (.token nt t [root p]) =
        issue (cfg.strict && legacy nt (root p)) (Syntax.result (data.code r.options.roundUp)) := by
  obtain ⟨xs,eq,h⟩ := lexical t p
  simp [kinds] at member
  rcases member with rfl|rfl|rfl|rfl
  · obtain ⟨rule,m,b⟩ := h.read.row
    change rule ∈ rulesNullLiteral at m
    cases List.mem_singleton.mp m
    obtain ⟨spell,rfl⟩ := b.bare
    refine ⟨.null,by rw [spell]; exact .null,fun r cfg => ?_⟩
    rw [eq]
    cases cfg with
    | mk _ _ strict _ _ _ => cases strict <;> rfl
  · obtain ⟨rule,m,b⟩ := h.read.row
    change rule ∈ rulesBooleanLiteral at m
    simp only [rulesBooleanLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · obtain ⟨spell,rfl⟩ := b.bare
      refine ⟨.boolean true,by rw [spell]; exact .yes,fun r cfg => ?_⟩
      rw [eq]
      simp only [Syntax.token,literalValue,spell]
      cases cfg.strict <;> rfl
    obtain ⟨spell,rfl⟩ := b.bare
    refine ⟨.boolean false,by rw [spell]; exact .no,fun r cfg => ?_⟩
    rw [eq]
    simp only [Syntax.token,literalValue,spell]
    cases cfg.strict <;> rfl
  · obtain ⟨value,shape,result⟩ := numeric h.read
    have coherent (choice : NumericText.Choice) :
        (Data.numeric value (Syntax.decimalDigits (.token .NumericLiteral t [root p]))).Coherent
          choice := by
      cases dd : Syntax.decimalDigits (.token .NumericLiteral t [root p]) with
      | none => trivial
      | some ds =>
        change (NumericText.decimalNumber choice ds).map Value.number = some (value choice)
        rw [← Syntax.decimal_numeric dd,eq]
        exact result choice
    refine ⟨_,.numeric shape coherent,fun r cfg => numeric_token p ?_⟩
    rw [eq]
    exact result _
  · obtain ⟨units,shape,decoded⟩ := string h
    refine ⟨_,.quoted shape,fun r cfg => string_token p ?_⟩
    rw [eq]
    exact decoded

end Ecma262.Runtime.LiteralAudit
