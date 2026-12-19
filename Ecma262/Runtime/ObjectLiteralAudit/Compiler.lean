module

public import Ecma262.Runtime.ObjectLiteralAudit.Grammar
public import Ecma262.Runtime.ObjectLiteralAudit.Methods
public import Ecma262.Runtime.LoopAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces slot Slot)
open LiteralObjects

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

private def ordinary (r : Realm) (cfg : Config) (nt : NT) (ps : List Piece) :
    Syntax.Translation Piece := do
  return ofPart (← LiteralObjects.production cfg nt (← ps.mapM toPart))

def assemble (r : Realm) (cfg : Config) (nt : NT) (ps : List Piece) :
    Syntax.Translation Piece := do
  if nt == .PropertyDefinition then
    if let [.member m] := ps then return ← literalMethod m
  ordinary r cfg nt ps

private def after (r : Realm) (cfg : Config) (nt : NT) (ps : List Piece) :
    Syntax.Translation Piece := do
  if nt == .PropertyDefinition then
    if let [.member m] := ps then return ← literalMethod m
  if let [.expr _,.template ..] := ps then
    return ← ordinary r cfg nt ps
  ordinary r cfg nt ps

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat}
    {tail : Bool} {nt : NT} {ps : List Piece} {ns : List Node}
    {ts : Stream} {ρ : Env} {params : List Argument}

private theorem after_eq : after r cfg nt ps = assemble r cfg nt ps := by
  unfold after assemble
  split <;> split <;> first | rfl | split <;> rfl

theorem compile_at :
    ∀ nt ∈ symbols, pieces r opts nt ns path cfg tail = .ok ps →
    compile r opts (.production nt ts ρ ns) path cfg tail = assemble r cfg nt ps := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' constructor
  all_goals
    first
    | exact fun _ h => h.elim
    | intro found
      conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2; tactic => exact found
      rcases ps with _|⟨p,_|⟨q,rest⟩⟩ <;> (try cases p) <;> rfl


/-- A child compiler hypothesis at a single grammar position. The cover
production itself cannot supply a successful child of PropertyDefinition. -/
inductive Input : Slot → Piece → Prop
  | terminal : Input (.word text) (.word text)
  | definitions : Input (.call .PropertyDefinitionList) (.part (.literal (.definitions xs)))
  | definition : Input (.call .PropertyDefinition) (.part (.literal (.definition x)))
  | reference : Input (.call .IdentifierReference) (.expr (Syntax.identifierExpr strict u))
  | assignment : Input (.call .AssignmentExpression) (.expr e)
  | initializer : Input (.call .Initializer) (.expr e)
  | property : Input (.call .PropertyName) (.part (.literal (.propertyName k)))
  | computed : Input (.call .ComputedPropertyName) (.part (.literal (.propertyName k)))
  | literal : Input (.call .LiteralPropertyName) (.part (.literal (.propertyName k)))
  | method : Input (.call .MethodDefinition) (.member (.method tree name kind))
  | generator : Input (.call .MethodDefinition) (.member (.generatorMethod tree name))
  | identifier : Input (.call .IdentifierName) (.part (Syntax.publicName u))
  | string : Input (.call .StringLiteral) (ofPart (Syntax.result (.literal (.string s))))
  | unavailable : Input (.call .StringLiteral) (ofPart (Syntax.result .missingString))
  | number : Input (.call .NumericLiteral) (ofPart (Syntax.result (.literal (.number n))))
  | decimal (found : ∀ up, ∃ n, NumericText.decimalNumber up ds = some n) :
      Input (.call .NumericLiteral) (ofPart (Syntax.result (.decimal ds)))
  | bigint : Input (.call .NumericLiteral) (ofPart (Syntax.result (.literal (.bigint z))))

def result (items : List IR.Property) (json : Bool := false) : Syntax.Translation Piece :=
  if duplicateProto items json then .error .syntaxError
  else .ok (ofPart (Syntax.result (.object items json)))

def shorthand (strict : Bool) (u : Units) : IR.Property :=
  if h : u.length < 2^53 then
    .shorthand ⟨u,h⟩ (Syntax.identifierExpr strict u).code
  else .oversizedShorthand ⟨u,Nat.le_of_not_lt h⟩

/-- The lowered method of an object literal. -/
def Kind.ir (tree : OrdinaryFunctionSyntax) (name : IR.PropName) : Kind → IR.Property
  | .standard kind => .method tree name kind
  | .generator => .generatorMethod tree name

theorem Kind.ir_denote (r : Realm) (kind : Kind) (tree : OrdinaryFunctionSyntax)
    (name : IR.PropName) :
    (kind.ir tree name).denote r = .method (kind.implementation tree (name.denote r)) := by
  cases kind <;> rfl

def methodResult (kind : Kind) (tree : OrdinaryFunctionSyntax) (name : IR.MethodKey) :
    Syntax.Translation Piece :=
  match name with
  | .privateIdentifier _ => .error .syntaxError
  | .property k =>
    if (match kind with
      | .generator => false
      | .standard _ => ScriptSyntax.hasDirectSuper tree.params tree.body)
    then .error .syntaxError
    else .ok (.part (.literal (.definition (kind.ir tree k))))

def decoded (u : Units) : IR.PropName :=
  if h : u.length < 2^53 then .text ⟨u,h⟩ else .unavailable

abbrev namePart (k : IR.PropName) : Piece := .part (.literal (.propertyName k))
abbrev itemPart (d : IR.Property) : Piece := .part (.literal (.definition d))
abbrev listPart (ds : List IR.Property) : Piece := .part (.literal (.definitions ds))

/-- Independent assembly rules determine an exact translation or a
syntax error, including the trailing comma and all shorthand lengths. -/
inductive Build : NT → List Piece → Syntax.Translation Piece → Prop
  | empty : Build .ObjectLiteral [.word [123],.word [125]] (result [])
  | object : Build .ObjectLiteral [.word [123],listPart xs,.word [125]] (result xs)
  | comma : Build .ObjectLiteral [.word [123],listPart xs,.word [44],.word [125]] (result xs)
  | single : Build .PropertyDefinitionList [itemPart x] (.ok (listPart [x]))
  | snoc : Build .PropertyDefinitionList [listPart xs,.word [44],itemPart x]
      (.ok (listPart (xs ++ [x])))
  | short : Build .PropertyDefinition [.expr (Syntax.identifierExpr strict u)]
      (.ok (itemPart (shorthand strict u)))
  | pair : Build .PropertyDefinition [namePart k,.word [58],.expr e]
      (.ok (itemPart (.pair k e.code)))
  | method : Build .PropertyDefinition [.member (.method tree name kind)]
      (methodResult (.standard kind) tree name)
  | generator : Build .PropertyDefinition [.member (.generatorMethod tree name)]
      (methodResult .generator tree name)
  | spread : Build .PropertyDefinition [.word [46,46,46],.expr e]
      (.ok (itemPart (.spread e.code)))
  | name : Build .PropertyName [namePart k] (.ok (namePart k))
  | identifier : Build .LiteralPropertyName [.part (Syntax.publicName u)] (.ok (namePart (decoded u)))
  | string : Build .LiteralPropertyName [ofPart (Syntax.result (.literal (.string s)))]
      (.ok (namePart (.text s)))
  | unavailable : Build .LiteralPropertyName [ofPart (Syntax.result .missingString)]
      (.ok (namePart .unavailable))
  | number : Build .LiteralPropertyName [ofPart (Syntax.result (.literal (.number n)))]
      (.ok (namePart (.numeric (.number n))))
  | decimal : Build .LiteralPropertyName [ofPart (Syntax.result (.decimal ds))]
      (.ok (namePart (.decimal ds)))
  | bigint : Build .LiteralPropertyName [ofPart (Syntax.result (.literal (.bigint z)))]
      (.ok (namePart (.numeric (.bigint z))))
  | computed : Build .ComputedPropertyName [.word [91],.expr e,.word [93]]
      (.ok (namePart (.computed e.code)))
  | invalid : Build .CoverInitializedName [.expr x,.expr e] (.error .syntaxError)


theorem built (proof : Build nt ps out) : assemble r cfg nt ps = out := by
  cases proof with
  | object | comma =>
    rename_i xs
    change (do return ofPart (← objectParts [.word [123],.literal (.definitions xs),.word [125]])) = _
    simp only [objectParts,result]
    simp only [pure_bind]
    split <;> rfl
  | short =>
    unfold shorthand Syntax.identifierExpr
    split <;> rfl
  | identifier =>
    unfold decoded Syntax.publicName
    split <;> rfl
  | method =>
    rename_i tree name kind
    cases name with
    | privateIdentifier => rfl
    | property k =>
      change literalMethod (.method tree (.property k) kind) = _
      simp only [literalMethod,methodResult]
      split <;> rfl
  | generator =>
    rename_i tree name
    cases name <;> rfl
  | _ => rfl

inductive Inputs : List Slot → List Piece → Prop
  | nil : Inputs [] []
  | cons (head : Input x p) (tail : Inputs xs rest) : Inputs (x :: xs) (p :: rest)

private theorem Inputs.pop (h : Inputs (x :: xs) ps) :
    ∃ p rest, ps = p :: rest ∧ Input x p ∧ Inputs xs rest := by
  cases h with
  | cons head tail => exact ⟨_,_,rfl,head,tail⟩

theorem typed (form : Form nt slots) (inputs : Inputs slots ps) :
    ∃ out, Build nt ps out := by
  cases form
  all_goals
    obtain ⟨_,_,rfl,head,tail1⟩ := Inputs.pop inputs
    cases head
  all_goals
    first
    | obtain ⟨_,_,rfl,head,tail2⟩ := Inputs.pop tail1
      cases head
    | cases tail1
  all_goals
    try
      first
      | obtain ⟨_,_,rfl,head,tail3⟩ := Inputs.pop tail2
        cases head
      | cases tail2
  all_goals
    try
      first
      | obtain ⟨_,_,rfl,head,tail4⟩ := Inputs.pop tail3
        cases head
        cases tail4
      | cases tail3
  · exact ⟨_,.empty⟩
  · exact ⟨_,.object⟩
  · exact ⟨_,.comma⟩
  · exact ⟨_,.single⟩
  · exact ⟨_,.snoc⟩
  · exact ⟨_,.short⟩
  · exact ⟨_,.pair⟩
  · exact ⟨_,.method⟩
  · exact ⟨_,.generator⟩
  · exact ⟨_,.spread⟩
  · exact ⟨_,.name⟩
  · exact ⟨_,.name⟩
  · exact ⟨_,.identifier⟩
  · exact ⟨_,.string⟩
  · exact ⟨_,.unavailable⟩
  · exact ⟨_,.number⟩
  · exact ⟨_,.decimal⟩
  · exact ⟨_,.bigint⟩
  · exact ⟨_,.computed⟩
  · exact ⟨_,.invalid⟩

/-- Every generated direct production, including the cover, has one of
the rules above under the child translation hypotheses. No unsupported
alternative is inserted for a valid translated form. -/
theorem parsed (symbol : nt ∈ symbols) (d : Parse source nt params ts)
    (children : pieces r opts nt (root d).children path cfg tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) :
    ∃ answer, Build nt ps answer ∧ compile r opts (root d) path cfg tail = answer := by
  obtain ⟨answer,proof⟩ := typed (shape symbol d) types
  refine ⟨_,proof,?_⟩
  cases d with
  | call _ _ _ _ more =>
    cases more
    exact (compile_at _ symbol children).trans (built proof)

theorem failed_at :
    ∀ nt ∈ symbols, pieces r opts nt ns path cfg tail = .error err →
    compile r opts (.production nt ts ρ ns) path cfg tail = .error err := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' constructor
  all_goals
    first
    | exact fun _ h => h.elim
    | intro bad
      conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2; tactic => exact bad

theorem cover_error (d : Parse source .CoverInitializedName params ts)
    (children : pieces r opts .CoverInitializedName (root d).children path cfg tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) :
    compile r opts (root d) path cfg tail = .error .syntaxError := by
  obtain ⟨_,proof,eq⟩ := parsed (by decide) d children types
  cases proof
  exact eq

end Ecma262.Runtime.ObjectLiteralAudit
