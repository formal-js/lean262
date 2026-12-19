module

public import Ecma262.Runtime.ArrowAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {nt : NT} {tree head params body : Node} {async : Bool}

def inner (cfg : Config) (body : Node) : Config :=
  {cfg with strict := hasUseStrictDirective body || cfg.strict}

/-- Strict code stays strict in an arrow function. -/
theorem inner_of_strict {cfg : Config} (body : Node) (h : cfg.strict = true) : inner cfg body = cfg := by
  cases cfg
  simp only at h
  subst h
  simp [inner]

def syntaxOf (cfg : Config) (path : List Nat) (nt : NT) (tree params body : Node) :
    OrdinaryFunctionSyntax :=
  ⟨sourceText tree.span,params,body,(inner cfg body).strict,nt == .AsyncArrowFunction,
    path,.ofConfig (inner cfg body)⟩

theorem Body.strict (form : Body async body) :
    conciseBodyContainsUseStrict body = hasUseStrictDirective body := by
  cases async <;> cases form <;> rfl

theorem Body.tail (form : Body async body) (strict : Bool) :
    Tail.functionRoot strict body = (strict && !async) := by
  cases async <;> cases form <;> cases strict <;> rfl

theorem Shape.bodyForm (shape : Shape nt tree head params body) :
    Body (nt == .AsyncArrowFunction) body := by
  cases shape <;> assumption

theorem Shape.complete (shape : Shape nt tree head params body)
    (ready : fullyRefined tree) :
    fullyRefined head ∧ fullyRefined params ∧ fullyRefined body := by
  cases shape
  all_goals
    have kids := ((Supplemental.complete_iff _).mp ready).2
    simp only [Node.children,List.forall_mem_cons] at kids
  · exact ⟨kids.1,kids.1,kids.2.2.1⟩
  · exact ⟨kids.2.1,kids.2.1,kids.2.2.2.1⟩
  · exact ⟨kids.1,((Supplemental.complete_iff _).mp kids.1).2 _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)),kids.2.2.1⟩

theorem ready {n : Node} (ok : fullyRefined n) : runtimeCoversReady n := by
  rw [runtimeCoversReady_eq]
  rwa [Supplemental.normalize_complete ok]

theorem Shape.fold (shape : Shape nt tree head params body)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool) :
    tree.fold (compileNode r opts) path cfg tail =
      functionPiece path cfg tree head body none
        (head.fold (compileNode r opts) (0::path)) (body.fold (compileNode r opts) (1::path)) := by
  cases shape <;> rfl

/-- Arrow-specific checks in execution order. The inferred name, if
any, is supplied at evaluation and does not change the syntax. Only
ordinary arrows test the compiled header for suspension. Async arrows
test the original cover before its replacement by AsyncArrowHead. -/
def steps (cfg : Config) (path : List Nat) (nt : NT) (tree head params body : Node)
    (first second : Syntax.Translation Piece) : Syntax.Translation Piece := do
  unless validLabelsFor (inner cfg body) body do throw (labelError body)
  let .params ps ← first | throw (.unsupported head.symbol)
  let .body code ← second | throw (.unsupported body.symbol)
  if hasUseStrictDirective body && !simpleParameters ps then throw .syntaxError
  if code.freeBreak || code.freeContinue || !code.namesValid ||
      (parameterNames ps).any (code.lexical.map LexicalName.name).contains then throw .syntaxError
  if nt == .ArrowFunction && (containsNonterminal head .YieldExpression ||
      containsNonterminal head .AwaitExpression) then
    throw .syntaxError
  return .expr (arrowExpression (syntaxOf cfg path nt tree params body))

theorem Shape.piece (shape : Shape nt tree head params body)
    (first second : Config → Bool → Syntax.Translation Piece) :
    functionPiece path cfg tree head body none first second =
      steps cfg path nt tree head params body
        (first (inner cfg body) false)
        (second (inner cfg body) (Tail.functionRoot (inner cfg body).strict body)) := by
  have dir := shape.bodyForm.strict
  have form := shape.bodyForm
  cases shape <;> cases form <;>
    unfold functionPiece <;> rw [dir] <;> rfl

theorem Shape.translate (shape : Shape nt tree head params body) (done : fullyRefined tree)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    translateBody r cfg opts tree path =
      steps cfg path nt tree head params body
        (translateBody r (inner cfg body) opts head (0::path))
        (translateBody r (inner cfg body) opts body (1::path)) := by
  obtain ⟨hd,_,bd⟩ := shape.complete done
  have noTail : Tail.functionRoot (inner cfg body).strict head = false := by
    cases shape <;> simp [Tail.functionRoot,ParameterAudit.Frame.node,Node.symbol]
  simp only [translateBody,ready done,ready hd,ready bd,Bool.not_true,Bool.false_eq_true,
    ite_false,noTail]
  rw [shape.fold,shape.piece]

structure Header (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (head params : Node) (ps : List Parameter) : Prop where
  bound : boundNames head = .ok (parameterNames ps)
  simple : SourceCode.simpleParameters head = simpleParameters ps
  count : expectedArgumentCount params = ParameterAudit.count ps
  translation : translateBody r cfg opts head path = ParameterAudit.checked true ps

theorem Shape.header (shape : Shape nt tree head params body) (done : fullyRefined tree)
    (operands : ParameterAudit.inputs r opts cfg path head) :
    ∃ ps, Header r opts cfg path head params ps := by
  have readyHead := ready (shape.complete done).1
  cases shape with
  | ordinary layout _ _ _ | direct layout _ _ _ _ =>
    obtain ⟨ps,proof⟩ := layout.compiles operands
    exact ⟨ps,proof.bound,proof.simple,proof.length,proof.translation layout readyHead⟩
  | @covered f b w ts ρ a σ t form _ word _ _ =>
    have layout := ParameterAudit.Layout.asyncHead (ts := a) (ρ := σ) word form
    obtain ⟨ps,proof⟩ := layout.compiles operands
    refine ⟨ps,proof.bound,proof.simple,?_,proof.translation layout readyHead⟩
    rw [← proof.length]
    change _ = ((formalItems (f.node .ArrowFormalParameters) ++ []).takeWhile _).length
    rw [List.append_nil]
    rfl

theorem Shape.static (shape : Shape nt tree head params body) (cfg : Config) :
    SourceCode.checkFunction cfg tree = (do
      SourceCode.checkParameters cfg.strict true head body
      if nt == .ArrowFunction && containsNonterminal head .YieldExpression then throw .syntaxError
      if nt == .ArrowFunction && containsNonterminal head .AwaitExpression then throw .syntaxError) := by
  have form := shape.bodyForm
  cases shape <;> cases form <;> rfl

theorem Shape.strictMode (shape : Shape nt tree head params body) :
    StrictMode.entersStrictFunction tree body = hasUseStrictDirective body ∧
    (StrictMode.entersStrictFunction tree head || StrictMode.pendingArrow tree head) =
      hasUseStrictDirective body := by
  have form := shape.bodyForm
  cases shape <;> cases form <;> constructor <;>
    simp [StrictMode.entersStrictFunction,StrictMode.pendingArrow,StrictMode.functionCode,
      StrictMode.isBody,Contains.ordinaryOrGenerator,ParameterAudit.Frame.node,
      Node.children,Node.symbol,bodyGoal,
      show (NT.AsyncArrowHead == NT.AsyncArrowBindingIdentifier) = false by rfl,
      show (NT.AsyncArrowHead == NT.CoverCallExpressionAndAsyncArrowHead) = false by rfl,
      show (NT.AsyncArrowHead == NT.AsyncConciseBody) = false by rfl]
