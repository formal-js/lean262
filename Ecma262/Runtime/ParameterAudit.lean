module

public import Ecma262.Runtime.ParameterAudit.Length
public import Ecma262.Runtime.ParameterAudit.Instantiation

@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax

variable {r : Realm} {opts : Options} {cfg src : Config} {path : List Nat}
    {nt : NT} {tree : Node} {f : Frame} {ps : List Parameter}
    {slots : FunctionSlots} {code : FunctionCode}

/-- The names include all nested bound names in source order. Function
length counts positions, not names. A top-level initializer ends the
count even when later parameters have no initializer. -/
structure Translation (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (tree : Node) (ps : List Parameter) : Prop where
  names : boundNames tree = .ok (parameterNames ps)
  simple : SourceCode.simpleParameters tree = simpleParameters ps
  length : expectedArgumentCount tree = count ps
  output : translateBody r cfg opts tree path =
    checked (demand cfg.strict nt tree) ps
  metadata : ∃ f, tree = f.node nt ∧ Metadata nt f ps

theorem Translation.rejected (result : Translation r opts cfg path nt tree ps) :
    translateBody r cfg opts tree path = .error .syntaxError ↔
      demand cfg.strict nt tree = true ∧ ¬(parameterNames ps).Nodup := by
  rw [result.output]
  simp [checked]

theorem Translation.installed (result : Translation r opts cfg path nt tree ps)
    (ran : Runs (ecmaDispatch initial options host policy) h
      (ordinaryFunctionCreate proto source tree body strict lexicalThis env priv async site sourceFlags)
      final (.ok fn)) :
    ∃ cell slots, final.objects fn = some cell ∧ cell.flavor = .function slots ∧
      slots.params = tree ∧
      cell.base.own lengthKey = some ⟨.data (.number (Number.ofInt (count ps))) false,false,true⟩ :=
  created_length result.length ran

theorem Form.translated (shape : Form nt tree) (ready : runtimeCoversReady tree = true)
    (ok : inputs r opts cfg path tree) :
    ∃ ps, Translation r opts cfg path nt tree ps := by
  obtain ⟨f,rfl,layout⟩ := shape
  obtain ⟨ps,result⟩ := layout.compiles ok
  exact ⟨ps,result.bound,result.simple,result.length,result.translation layout ready,
    f,rfl,result.toMetadata⟩

theorem translated_parse (parse : Parse src nt args ts) (goal : nt ∈ roots)
    (ready : runtimeCoversReady (root parse) = true) (ok : inputs r opts cfg path (root parse)) :
    ∃ ps, Translation r opts cfg path nt (root parse) ps :=
  (generated parse goal).translated ready ok

/-- Starting at ASI.RefinedText includes both the primary derivation and
any necessary supplemental parse. In particular no parameter expression
is taken from the discarded cover. -/
theorem translated_text (parse : ASI.RefinedText src nt args source tree)
    (goal : nt ∈ roots ∨ nt = .ArrowParameters) (ok : inputs r opts cfg path tree) :
    ∃ ps, Translation r opts cfg path nt tree ps :=
  (fromText parse goal).translated parse.ready ok

theorem function_metadata (shape : Form nt slots.params)
    (ready : runtimeCoversReady slots.params = true)
    (ok : inputs r opts (slots.config r) (0::slots.site.path) slots.params)
    (compiled : compileFunction r slots opts = .ok code) :
    boundNames slots.params = .ok (parameterNames code.params) ∧
    SourceCode.simpleParameters slots.params = simpleParameters code.params ∧
    expectedArgumentCount slots.params = count code.params ∧
    ∃ f, slots.params = f.node nt ∧ Metadata nt f code.params ∧
      (uniqueAt slots.strict nt f = true → (parameterNames code.params).Nodup) := by
  have success := compiled_parameters compiled
  obtain ⟨frame,treeEq,layout⟩ := shape
  rw [treeEq] at ok ready success ⊢
  obtain ⟨ps,proof⟩ := layout.compiles ok
  obtain ⟨rfl,valid⟩ := proof.names_valid layout ready success
  exact ⟨proof.bound,proof.simple,proof.length,frame,rfl,proof.toMetadata,valid⟩

theorem simple_no_expression (simple : simpleParameters ps = true) :
    containsExpression ps = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨_,_|_,_|_⟩|⟨_,_,_⟩ <;>
      simp [simpleParameters] at simple
    exact ih (List.all_eq_true.mpr simple)

theorem initialized_expression (init : hasInitializer ps = true) :
    containsExpression ps = true := by
  obtain ⟨p,member,yes⟩ := List.any_eq_true.mp init
  exact List.any_eq_true.mpr ⟨p,member,by cases p <;> simp_all [Parameter.initializer]⟩

theorem compiled_instantiation {δ : Dispatch} (fn : ObjectId) (args : List Value)
    (parse : ASI.RefinedText src nt params source slots.params)
    (goal : nt ∈ roots ∨ nt = .ArrowParameters)
    (ok : inputs r opts (slots.config r) (0::slots.site.path) slots.params)
    (compiled : compileFunction r slots opts = .ok code) (bound : boundNames slots.params = .ok names) :
    ReferenceRecords.run δ (functionDeclarationInstantiation r fn slots code args) =
      ReferenceRecords.followed
        (ReferenceRecords.run δ (prepare r fn slots code args names (SourceCode.simpleParameters slots.params)))
        fun env => ReferenceRecords.followed (arguments δ r args) fun it =>
          ReferenceRecords.followed (initializeList δ r slots.strict
            (if names.Nodup then some env else none) code.params it)
            fun _ => ReferenceRecords.run δ (afterBinding slots code names env) := by
  obtain ⟨_,_,_,_,eq,facts,_⟩ := function_metadata (fromText parse goal) parse.ready ok compiled
  exact instantiation args facts eq bound

end Ecma262.Runtime.ParameterAudit
