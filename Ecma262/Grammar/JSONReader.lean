module

public import Ecma262.Grammar.JSONReader.Syntax
public import Ecma262.Grammar.JSONReader.Wrapper

@[expose] public section

namespace Ecma262.Grammar.JSONReader
open Runtime.JSON JSONScript

variable {choice : NumericText.Choice} {s : JSString}

/-- Both the raw derivation and the resolved tree are ordinary Lean
data, independent of the proof of their correctness. -/
structure Parsed (choice : NumericText.Choice) (s : JSString) where
  tree : Tree
  tokens : Stream
  code : ScriptCode choice tokens tree
  scanned : ScanProof s tokens
  document : Parser.document choice s = some tree

namespace Parsed

def parse (x : Parsed choice s) : Parse {} .Script [] x.tokens := x.code.parse

def refined (x : Parsed choice s) : Node := x.code.refined

theorem derived (x : Parsed choice s) :
    ASI.RefinedText {} .Script [] (Script.wrapped s) x.refined := by
  obtain ⟨_,lexed⟩ := x.scanned.contextual
  exact refined_text lexed (x.scanned.steps x.parse) x.code.full

theorem symbol (x : Parsed choice s) : x.refined.symbol = some .Script := by
  rw [refined,← x.code.full.refines.symbol]
  have isScript {ts : Stream} (p : Parse {} .Script [] ts) : (root p).symbol = some .Script := by
    cases p with
    | call _ _ _ _ next => cases next; rfl
  exact isScript _

theorem checked (x : Parsed choice s) :
    SourceCode.checkMode .script {} x.refined true = .ok () :=
  x.code.checked.sourceChecked x.symbol

theorem valid (x : Parsed choice s) : ValidExpressions {} false true x.refined :=
  x.code.checked.valid

theorem raw (x : Parsed choice s) : rawTokens x.tokens = Script.wrapped s := x.scanned.raw

theorem projections (x : Parsed choice s) :
    Script.project choice (root x.parse) = some x.tree ∧
    Script.project choice x.refined = some x.tree := ⟨x.code.rawValue,x.code.value⟩

/-- Recover code units from the token stream. Only the wrapper is
removed, leaving any whitespace on either side of the JSON value. -/
def units (x : Parsed choice s) : Units :=
  (rawTokens x.tokens).tail.dropLast.dropLast.flatMap UTF16.encode

theorem lossless (x : Parsed choice s) : x.units = s.val := by
  unfold units
  rw [x.raw]
  change ((UTF16.stringToCodePoints s ++ [41,59]).dropLast.dropLast).flatMap UTF16.encode = _
  rw [show [41,59] = ([41] ++ [59] : Source) by rfl,← List.append_assoc,
    List.dropLast_concat,List.dropLast_concat]
  exact Quoted.encoded_points _

theorem spans (x : Parsed choice s) :
    rawTokens (root x.parse).span = Script.wrapped s ∧
      rawTokens x.refined.span = Script.wrapped s := by
  have full := x.code.full.refines.span
  rw [root_span] at full
  rw [root_span,refined,← full]
  exact ⟨x.raw,x.raw⟩

theorem witness (x : Parsed choice s) :
    ∃ w : Script.Witness s, Contextual w ∧ root w.derivation = root x.parse ∧
      Script.project choice (root w.derivation) = some x.tree := by
  obtain ⟨gs,lex⟩ := x.scanned.contextual
  exact ⟨⟨{},rfl,gs,_,lex.scan,x.parse⟩,⟨rfl,lex,x.scanned.steps _,x.raw⟩,rfl,x.code.rawValue⟩

theorem agreement (r : Runtime.Realm) (x : Parsed r.options.roundUp s) :
    ∃ w : Script.Witness s, Contextual w ∧ root w.derivation = root x.parse ∧
      Script.checked r s w = parseJSON r s := by
  obtain ⟨w,ctx,raw,project⟩ := x.witness
  exact ⟨w,ctx,raw,Script.agree r s w x.tree project x.document⟩

end Parsed

/-- Recover the compiler's output on a complete ECMA-404 derivation.
No unverified failure case is needed. -/
def build {tokens : JSONText.Tokens} (inputs : List (Input choice))
    (expr : JSONText.Expression tokens tree) (align : inputs.map Input.token = tokens) :
    Code choice (expand inputs) tree := by
  have success : ∃ code, compile choice tree inputs = some (code,[]) ∧
      code.ts = expand inputs ∧ code.tree = tree := by
    simpa using compiled expr inputs align []
  match found : compile choice tree inputs with
  | none => exact False.elim (by obtain ⟨_,ok,_⟩ := success; rw [found] at ok; contradiction)
  | some (code,rest) =>
    have same : code.ts = expand inputs ∧ code.tree = tree := by
      obtain ⟨_,read,ok⟩ := success
      rw [found] at read
      cases read
      exact ok
    rw [← same.1,← same.2]
    exact code.code

def assemble (s : JSString) (ts : JSONText.Tokens) (tree : Tree)
    (scan : JSONText.Scan choice s.val ts) (expr : JSONText.Expression ts tree) :
    Parsed choice s := by
  have valid := Projection.valid_scan scan
  let input := locate [] s.val ts valid
  let body := build input.1 expr (locate_originals [] s.val ts valid)
  exact ⟨tree,scriptTokens input.1 input.2,wrap rfl rfl rfl body,scanned scan valid,
    (JSONText.document_tree _ _ _).mpr ⟨ts,scan,expr⟩⟩

/-- Only a successful scan and a closed parser stack enter the compiler. -/
def read (choice : NumericText.Choice) (s : JSString) : Option (Parsed choice s) :=
  match scan : Parser.tokenize choice s with
  | none => none
  | some ts =>
    match structureProof : ts.foldlM Parser.consume (.root,[]) with
    | some (.complete tree,[]) =>
      some (assemble s ts tree ((JSONText.Scanner.tokenize_exact _ _ _).mp scan)
        ((JSONText.Structure.exact_structure _ _).mp structureProof))
    | _ => none

theorem read_tree (choice : NumericText.Choice) (s : JSString) :
    (read choice s).map Parsed.tree = Parser.document choice s := by
  unfold read Parser.document
  split
  · rename_i scan; rw [scan]; rfl
  · rename_i ts scan
    conv => rhs; rw [scan]; simp only [bind,Option.bind]
    split
    · rename_i success
      conv => rhs; rw [success]
      rfl
    · rename_i invalid
      cases h : ts.foldlM Parser.consume (.root,[]) with
      | none => rfl
      | some pair =>
        obtain ⟨ctx,stack⟩ := pair
        cases ctx <;> cases stack <;> first | rfl | exact False.elim (invalid _ h)

theorem success (choice : NumericText.Choice) (s : JSString) :
    (read choice s).isSome = true ↔ JSONText.Text (UTF16.stringToCodePoints s) := by
  rw [← JSONText.exact choice,← read_tree]
  cases read choice s <;> simp

theorem failure (choice : NumericText.Choice) (s : JSString) :
    read choice s = none ↔ ¬ JSONText.Text (UTF16.stringToCodePoints s) := by
  rw [← success choice s]
  cases read choice s <;> simp

/-- Start from a successful recognition of this particular input. -/
def accepted (choice : NumericText.Choice) (s : JSString)
    (doc : Parser.document choice s = some tree) :
    {x : Parsed choice s // x.tree = tree} := by
  have found := (read_tree choice s).trans doc
  match eq : read choice s with
  | none => exact False.elim (by rw [eq] at found; contradiction)
  | some x =>
    refine ⟨x,?_⟩
    rw [eq,Option.map_some] at found
    exact Option.some.inj found

/-- The units interface checks precisely the ECMAScript string length
limit. No conversion to host scalar strings is involved. -/
def readUnits (choice : NumericText.Choice) (us : Units) :
    Option (Σ s, Parsed choice s) := do
  let s ← fromUnits us
  return ⟨s,← read choice s⟩

theorem units_iff (choice : NumericText.Choice) (us : Units) :
    (readUnits choice us).isSome = true ↔ us.length < 2^53 ∧ JSONText.Document us := by
  unfold readUnits fromUnits
  split
  · rename_i bound
    have iff := success choice ⟨us,bound⟩
    rw [JSONText.text_encoding] at iff
    simp only [bind,Option.bind,bound,true_and]
    cases eq : read choice ⟨us,bound⟩ <;> rw [eq] at iff <;> exact iff
  · rename_i tooLong
    simp [tooLong]

theorem preserves_units (ok : readUnits choice us = some result) :
    result.2.units = us := by
  unfold readUnits at ok
  obtain ⟨s,converted,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,_,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  exact x.lossless.trans ((JSONText.fromUnits_iff _ _).mp converted)

/-- Evaluate the projection of the computed, refined ECMAScript Script.
A failed scan or failed structure check takes the syntax-error route. -/
def evaluate (r : Runtime.Realm) (s : JSString) : Runtime.Program ParseResult :=
  evaluateDocument r ((read r.options.roundUp s).bind fun x =>
    Script.project r.options.roundUp x.refined)

theorem evaluation (r : Runtime.Realm) (s : JSString) :
    evaluate r s = parseJSON r s := by
  unfold evaluate parseJSON
  rw [← read_tree]
  cases read r.options.roundUp s with
  | none => rfl
  | some x => exact congrArg (evaluateDocument r) x.projections.2

end Ecma262.Grammar.JSONReader
