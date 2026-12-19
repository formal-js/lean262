module

public import Ecma262.Runtime.LiteralAudit.Checks
public import Ecma262.Runtime.ReferenceRecords.Access

@[expose] public section

/-!
The four alternatives of Literal, draft lines 18628–18654. A
Description selects a generated lexical derivation and a mathematical
description of the literal's value. It can be obtained both from an
arbitrary parsed Literal / literal PrimaryExpression, and for an
Expression built around any admissible token. The same description
applies to strict and non-strict contexts and to every Realm.
-/

namespace Ecma262.Runtime.LiteralAudit
open Grammar ScriptSyntax
open StringNumeric (rounded_not_nan)

inductive LiteralPrimitive : Value → Prop
  | null : LiteralPrimitive .null
  | boolean : LiteralPrimitive (.boolean b)
  | number (defined : n ≠ .nan) : LiteralPrimitive (.number n)
  | bigint : LiteralPrimitive (.bigint z)
  | string : LiteralPrimitive (.string s)

theorem NumericMeaning.primitive {numericOf : NumericText.Choice → Value} (h : NumericMeaning ds numericOf) (choice : NumericText.Choice) :
    LiteralPrimitive (numericOf choice) := by
  cases h with
  | decimal form =>
    apply LiteralPrimitive.number
    rw [DecimalMV.round_eq _ _ form.valid]
    exact rounded_not_nan _ _ _ _
  | decimalBig | nonDecimalBig => exact .bigint
  | nonDecimal | legacy => exact .number (rounded_not_nan _ _ _ _)

theorem Meaning.primitive (form : Meaning c nt ds data)
    (ok : data.value choice = some v) : LiteralPrimitive v := by
  cases form with
  | null => cases ok; exact .null
  | yes | no => cases ok; exact .boolean
  | numeric num => cases ok; exact num.primitive _
  | quoted =>
    simp only [Data.value,Option.map_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .string

theorem Data.present {data : Data} (h : data.value choice = some v) :
    data.program choice = .done v := by
  cases data with
  | quoted units =>
    simp only [value,Option.map_eq_some_iff] at h
    obtain ⟨_,eq,rfl⟩ := h
    simp [program,SourceBounds.programOf,eq]
  | _ => cases h; rfl

theorem Data.absent {data : Data} (h : data.value choice = none) :
    ∃ u, data = Data.quoted u ∧ 2^53 ≤ u.length ∧ data.program choice = required none := by
  cases data with
  | quoted units =>
    simp only [value,Option.map_eq_none_iff] at h
    refine ⟨units,rfl,?_,by simp [program,SourceBounds.programOf,h]⟩
    exact Nat.le_of_not_lt (fun lt => by simp [fromUnits,lt] at h)
  | _ => contradiction

namespace Description

variable {c : Config} {n : Node} {δ : Dispatch} {r : Realm} {h final : Heap}

def result (d : Description c n) (r : Realm) := d.data.value r.options.roundUp

theorem eval_value (d : Description c n) (ok : d.result r = some v) :
    d.eval r = .done (.value v) := by
  rw [eval,program,Data.present ok]
  rfl

theorem eval_missing (d : Description c n) (absent : d.result r = none)
    (f : Operand → Program α) (out : Outcome α) :
    ¬Runs δ h (Program.bind (d.eval r) f) final out := by
  obtain ⟨_,_,_,blocked⟩ := Data.absent absent
  rw [eval,program,blocked]
  simp only [Bind.bind,Program.bind_assoc]
  intro run
  rcases Conventions.question_iff.mp run with ⟨_,_,bad,_⟩|⟨_,bad,_⟩ <;>
    exact EnvironmentRecords.no_required bad

theorem evaluation (d : Description c n) :
    Runs δ h (d.eval r) final out ↔
    ∃ v, d.result r = some v ∧ LiteralPrimitive v ∧ final = h ∧ out = .ok (.value v) := by
  cases value : d.result r with
  | some v =>
    rw [d.eval_value value]
    simp only [Option.some.injEq,exists_eq_left',d.meaning.primitive value,true_and]
    exact EnvironmentRecords.finish_iff
  | none =>
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    obtain ⟨_,_,_,blocked⟩ := Data.absent value
    rw [eval,program,blocked]
    intro run
    rcases Conventions.question_iff.mp run with ⟨_,_,bad,_⟩|⟨_,bad,_⟩ <;>
      exact EnvironmentRecords.no_required bad

theorem get_value (d : Description c n) :
    Runs δ h (evalValue r (d.eval r)) final out ↔
    ∃ v, d.result r = some v ∧ LiteralPrimitive v ∧ final = h ∧ out = .ok v := by
  cases value : d.result r with
  | some v =>
    rw [d.eval_value value]
    simp only [Option.some.injEq,exists_eq_left',d.meaning.primitive value,true_and]
    exact EnvironmentRecords.finish_iff
  | none =>
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    exact d.eval_missing value _ _

theorem rejected (d : Description c n) (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    translateExpression r opts cfg n path = .error .syntaxError ↔
      (cfg.strict || cfg.moduleGoal) ∧ legacy d.nt (root d.parse) := by
  rw [d.translate]
  simp [issue,forbidden]

/-- Execution of the translated expression neither allocates nor changes
the heap. An oversized String is accepted when lexically valid but has
no required evaluation result, even an abrupt result. -/
theorem execution (d : Description c n) (opts : Options) (cfg : Config) (path : List Nat) :
    (∃ prog, translateExpression r opts cfg n path = .ok prog ∧ Runs δ h prog final out) ↔
    d.forbidden (cfg.strict || cfg.moduleGoal) = false ∧
      ∃ v, d.result r = some v ∧ LiteralPrimitive v ∧ final = h ∧ out = .ok (.value v) := by
  rw [d.translate]
  cases d.forbidden (cfg.strict || cfg.moduleGoal) <;> simp [issue,d.evaluation]

theorem overflow (d : Description c n) (cfg : Config) (opts : Options) (path : List Nat)
    (allowed : d.forbidden (cfg.strict || cfg.moduleGoal) = false)
    (absent : d.result r = none) :
    (∃ units, d.data = .quoted units ∧ 2^53 ≤ units.length) ∧
    translateExpression r opts cfg n path = .ok (d.eval r) ∧
    ∀ (δ : Dispatch) (h final : Heap) out, ¬Runs δ h (d.eval r) final out := by
  obtain ⟨u,eq,big,_⟩ := Data.absent absent
  refine ⟨⟨u,eq,big⟩,by rw [d.translate,allowed];rfl,?_⟩
  intro δ h final out
  simp [d.evaluation,absent]

theorem missing_iff (d : Description c n) :
    d.result r = none ↔ ∃ u, d.data = .quoted u ∧ 2^53 ≤ u.length := by
  constructor
  · intro absent
    obtain ⟨u,eq,big,_⟩ := Data.absent absent
    exact ⟨u,eq,big⟩
  rintro ⟨u,eq,big⟩
  simp [result,eq,Data.value,fromUnits,Nat.not_lt.mpr big]

end Description

/-- A tokenization and lexical parse produce a syntactically derived
evaluation witness. No assumption of uniqueness of the tokenization
or parse is used. A module goal always selects strict semantics. -/
theorem source_execution (member : nt ∈ kinds) (t : Token) (p : Parse c nt [] (input t.text))
    (args : List Argument) (lexed : tokenizes c contexts source [t]) :
    ∃ d : Description c (root (expression member t p args)),
      d.nt = nt ∧ d.t = t ∧ root d.parse = root p ∧
      ∀ r calls δ h v, d.forbidden (c.strict || c.moduleGoal) = false →
        d.result r = some v →
        Syntax.Evaluates r c calls contexts source args δ h h (.ok (.value v)) := by
  obtain ⟨d,kind,token,tree⟩ := describe member t p (expression_spine member t p args)
  refine ⟨d,kind,token,tree,?_⟩
  intro r calls δ h v valid value
  refine .parsed lexed (expression member t p args) (p := d.eval r) ?_ ?_
  · rw [d.expression,valid]
    rfl
  rw [d.eval_value value]
  exact .done

/-- Lift an exact token result through either a literal primary or
all precedence wrappers. The right side calls the lexical operation
on precisely the original token and its original derivation. -/
theorem from_token (member : nt ∈ kinds) (t : Token) (p : Parse c nt [] (input t.text))
    (spine : Spine nt t (root p) n) (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    translateExpression r opts cfg n path = (do
      let .expression x ← Syntax.token r {cfg with strict := cfg.strict || cfg.moduleGoal}
        nt (.token nt t [root p]) | throw (.unsupported (some nt))
      return x.eval r) := by
  obtain ⟨d,kind,tok,tree⟩ := describe member t p spine
  have step := d.translates r {cfg with strict := cfg.strict || cfg.moduleGoal}
  rw [tree,kind,tok] at step
  rw [d.translate,step]
  unfold Description.forbidden
  rw [tree,kind]
  cases ((cfg.strict || cfg.moduleGoal) && legacy nt (root p))
  · exact congrArg Except.ok (d.code_eval r).symm
  · rfl

end Ecma262.Runtime.LiteralAudit
