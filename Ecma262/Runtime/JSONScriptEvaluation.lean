module

public import Ecma262.Grammar.JSONScript.Early
public import Ecma262.Runtime.JSONEvaluation
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.JSON.Script
open Grammar JSONScript LiteralEvaluation

/-- The full record in ParseJSON, including the Script node used to
recover nested source spellings. The runtime's ParseResult holds its
projection onto the JSON fragment instead. -/
structure Record where
  parseNode : Node
  value : Value

def record (node : Node) : Completion → Program Record
  | .normal (some v) => .done ⟨node,v⟩
  | .throw v => .fail (.thrown v)
  | _ => required none

/-- Evaluation specialized to the single expression statement generated
by wrapping an ECMA-404 text. Its nested literal algorithms run in the
ParseJSON context, including the special treatment of __proto__. -/
def evaluate (r : Realm) (node : Node) : Program Record :=
  match project r.options.roundUp node with
  | none => required none
  | some t =>
    Program.bind (expressionStatement r (operand (literalTree r t))) (record node)

def readBack (choice : NumericText.Choice) (rec : Record) : Program ParseResult :=
  match project choice rec.parseNode with
  | none => required none
  | some t => .done ⟨t,rec.value⟩

theorem evaluated (projects : project r.options.roundUp node = some t) :
    evaluate r node = Program.bind (evaluateTree r t) (fun v => .done ⟨node,v⟩) := by
  rw [evaluate,projects]
  change Program.bind (expressionStatement _ _) _ = _
  rw [expression_statement,Program.bind_assoc]
  rfl

theorem projected (projects : project r.options.roundUp node = some t)
    (doc : Parser.document r.options.roundUp s = some t) :
    Program.bind (evaluate r node) (readBack r.options.roundUp) = parseJSON r s := by
  rw [evaluated projects,Program.bind_assoc,parseJSON,doc]
  change Program.bind (evaluateTree r t)
    (fun v => readBack r.options.roundUp ⟨node,v⟩) = _
  have same : (fun v => readBack r.options.roundUp ⟨node,v⟩) =
      (fun v => Program.done (ParseResult.mk t v)) := by
    funext v
    simp only [readBack,projects]
  rw [same]
  rfl

/-- Both directions, including the exact final heap. A successful
evaluation retains the full Script, even when keys repeat or a property
name has multiple source spellings. -/
theorem result_iff (projects : project r.options.roundUp node = some t)
    (doc : Parser.document r.options.roundUp s = some t) :
    Runs δ h (evaluate r node) h' (.ok ⟨node,v⟩) ↔
      Runs δ h (parseJSON r s) h' (.ok ⟨t,v⟩) := by
  rw [evaluated projects,parseJSON,doc]
  change _ ↔ Runs δ h (Program.bind (evaluateTree r t) (fun v => .done (ParseResult.mk t v))) _ _
  rw [Conventions.steps_iff,Conventions.steps_iff]
  constructor <;> rintro ⟨mid,answer,run,tail⟩ <;> cases answer <;> cases tail
  all_goals exact ⟨_,_,run,.done⟩

theorem error_iff (projects : project r.options.roundUp node = some t)
    (doc : Parser.document r.options.roundUp s = some t) :
    Runs δ h (evaluate r node) h' (.error e) ↔
      Runs δ h (parseJSON r s) h' (.error e) := by
  rw [evaluated projects,parseJSON,doc]
  change _ ↔ Runs δ h (Program.bind (evaluateTree r t) (fun v => .done (ParseResult.mk t v))) _ _
  rw [Conventions.steps_iff,Conventions.steps_iff]
  constructor <;> rintro ⟨mid,answer,run,tail⟩ <;> cases answer <;> cases tail
  all_goals exact ⟨_,_,run,.done⟩

structure Derived (r : Realm) (s : JSString) (node : Node) (t : Tree) : Prop where
  text : JSONText.Text (UTF16.stringToCodePoints s)
  parsed : ASI.RefinedText {} .Script [] (wrapped s) node
  goal : node.symbol = some .Script
  expressions : ValidExpressions {} false true node
  checked : SourceCode.checkMode .script {} node true = .ok ()
  doc : Parser.document r.options.roundUp s = some t
  projects : project r.options.roundUp node = some t

/-- From the ECMA-404 grammar alone, obtain a Script passing lexical
goals, ASI, cover refinement and source-level early errors. The initial
and refined trees come from the same token stream. -/
theorem derive (r : Realm) (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ (w : Witness s) (node : Node) (t : Tree), Contextual w ∧ FullyRefines {} (root w.derivation) node ∧
      Derived r s node t ∧ checked r s w = parseJSON r s := by
  obtain ⟨t,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  obtain ⟨w,n,ctx,ref,parsed,old,new,goal,cert⟩ := certified_document doc
  have accepted := cert.sourceChecked goal
  exact ⟨w,n,t,ctx,ref,⟨text,parsed,goal,cert.valid,accepted,doc,new⟩,agree r s w t old doc⟩

/-- Replacing the projected evaluator with a Script that returns the
actual Parse Node preserves all effects, including those of a consumer
of the record. This statement requires no determinism of heap allocation
or of host calls. -/
theorem Derived.continueWith (d : Derived r s node t) (k : ParseResult → Program α) :
    Program.bind (parseJSON r s) k =
      Program.bind (evaluate r node) (fun recd => k ⟨t,recd.value⟩) := by
  rw [parseJSON,d.doc,evaluated d.projects]
  change Program.bind (Program.bind (evaluateTree r t) (fun v => .done (ParseResult.mk t v))) k = _
  rw [Program.bind_assoc,Program.bind_assoc]
  rfl

def revive (r : Realm) (reviver : Value) (recd : ParseResult) : Program Value := do
  unless ← isCallable reviver do return recd.value
  let .object f := reviver | required none
  let holder ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow holder (.str JSString.empty) recd.value
  let snapshot ← createJSONParseRecord r recd.tree JSString.empty recd.value
  internalizeJSONProperty r holder JSString.empty f (some snapshot)

/-- The same expression evaluation and subsequent internalization as
JSON.parse, for any reviver. The Script's ParseNode and Value are both
used by the continuation, with a fresh projection for the saved source. -/
def parseFromScript (r : Realm) (node : Node) (reviver : Value) : Program Value := do
  let recd ← evaluate r node
  revive r reviver (← readBack r.options.roundUp recd)

theorem Derived.parse (d : Derived r s node t) (reviver : Value) :
    JSON.parse r (.string s) reviver = parseFromScript r node reviver := by
  change Program.bind (parseJSON r s) (revive r reviver) =
    Program.bind (evaluate r node) (fun a =>
      Program.bind (readBack r.options.roundUp a) (revive r reviver))
  rw [← Program.bind_assoc,projected d.projects d.doc]

theorem all_inputs (r : Realm) (s : JSString) :
    (¬JSONText.Text (UTF16.stringToCodePoints s) ∧
      ∀ reviver, JSON.parse r (.string s) reviver = .raise .syntaxError) ∨
    ∃ node t, Derived r s node t ∧
      ∀ reviver, JSON.parse r (.string s) reviver = parseFromScript r node reviver := by
  by_cases good : JSONText.Text (UTF16.stringToCodePoints s)
  · obtain ⟨_,n,t,_,_,d,_⟩ := derive r s good
    exact .inr ⟨n,t,d,d.parse⟩
  · refine .inl ⟨good,fun reviver => ?_⟩
    change Program.bind (parseJSON r s) (revive r reviver) = _
    rw [JSONText.invalid_throws r s good]
    rfl

end Ecma262.Runtime.JSON.Script
