module

public import Ecma262.Grammar.Chart
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

namespace Refinement

/-- Partial results are useful internally while visiting siblings. The
public operation returns only a witness of full refinement. -/
abbrev Search (c : Config) :=
  (raw : Node) → Except Miss {tree : Node // Refines c raw tree}

def children (visit : Search c) :
    (xs : List Node) → Except Miss {ys : List Node // RefinesChildren c xs ys}
  | [] => .ok ⟨[],.nil⟩
  | x :: xs => do
    let ⟨y,head⟩ ← visit x
    let ⟨ys,tail⟩ ← children visit xs
    return ⟨y::ys,.cons head tail⟩

def ordinary (visit : Search c) (nt : NT) (ts : Stream) (env : Env) (xs : List Node) :
    Except Miss {tree // Refines c (.production nt ts env xs) tree} := do
  let ⟨ys,below⟩ ← children visit xs
  return ⟨.production nt ts env ys,.production below⟩

theorem lhs_kind
    (ok : Supplemental.assignmentContext nt before cover after = true) :
    cover.symbol = some .LeftHandSideExpression := by
  unfold Supplemental.assignmentContext at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1

/-- Reparse only the destructuring target, then visit the right-hand side
and any other siblings that follow it. The prefix of a for-in/of head
contains only terminal symbols. -/
def assignment (c : Config) (budget : Nat) (visit : Search c)
    (nt : NT) (ts : Stream) (env : Env) (before : List Node) (cover : Node)
    (after : List Node) :
    Except Miss {tree // Refines c (.production nt ts env (before ++ cover :: after)) tree} := do
  if ok : Supplemental.assignmentContext nt before cover after then
    let p ← parse c .AssignmentPattern (arrowArgs env) cover.span budget
    let ⟨y,sub⟩ ← visit (root p)
    let ⟨ys,rest⟩ ← children visit after
    return ⟨.production nt ts env (before ++ y :: ys),
      .assignment cover (lhs_kind ok) ok p sub rest⟩
  else ordinary visit nt ts env (before ++ cover :: after)

/-- Dispatch on the enclosing grammar alternative. Discarded cover
subtrees are deliberately not visited. Their replacement parses may
introduce fresh cover requests, which use the same search recursively. -/
def step (c : Config) (budget : Nat) (visit : Search c) : Search c
  | .production .PrimaryExpression ts env [x] => do
    if k : x.symbol = some .CoverParenthesizedExpressionAndArrowParameterList then
      let p ← parse c .ParenthesizedExpression (arrowArgs env) x.span budget
      let ⟨y,sub⟩ ← visit (root p)
      return ⟨.production .PrimaryExpression ts env [y],.grouping x k p sub⟩
    else ordinary visit .PrimaryExpression ts env [x]
  | .production .ArrowParameters ts env [x] => do
    if k : x.symbol = some .CoverParenthesizedExpressionAndArrowParameterList then
      let p ← parse c .ArrowFormalParameters (arrowArgs env) x.span budget
      let ⟨y,sub⟩ ← visit (root p)
      return ⟨.production .ArrowParameters ts env [y],.arrow x k p sub⟩
    else ordinary visit .ArrowParameters ts env [x]
  | .production .CallExpression ts env [x] => do
    if k : x.symbol = some .CoverCallExpressionAndAsyncArrowHead then
      let p ← parse c .CallMemberExpression (arrowArgs env) x.span budget
      let ⟨y,sub⟩ ← visit (root p)
      return ⟨.production .CallExpression ts env [y],.callMember x k p sub⟩
    else ordinary visit .CallExpression ts env [x]
  | .production .AsyncArrowFunction ts env [x,arrow,body] => do
    if k : x.symbol = some .CoverCallExpressionAndAsyncArrowHead then
      if valid : validAsyncCover x then
        let p ← parse c .AsyncArrowHead [] x.span budget
        let ⟨y,sub⟩ ← visit (root p)
        let ⟨z,tail⟩ ← visit body
        return ⟨.production .AsyncArrowFunction ts env [y,arrow,z],.asyncArrow x k valid p sub tail⟩
      else throw .noWitness
    else ordinary visit .AsyncArrowFunction ts env [x,arrow,body]
  | .production .UnaryExpression ts env [x] => do
    if k : x.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      let p ← parse c .AwaitExpression [if env .Yield then .on .Yield else .off .Yield] x.span budget
      let ⟨y,sub⟩ ← visit (root p)
      return ⟨.production .UnaryExpression ts env [y],.awaitExpression x k p sub⟩
    else ordinary visit .UnaryExpression ts env [x]
  | .production .AwaitUsingDeclaration ts env [x,bindings,semi] => do
    if k : x.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      let p ← parse c .AwaitUsingDeclarationHead [] x.span budget
      let ⟨ys,tail⟩ ← visit bindings
      return ⟨.production .AwaitUsingDeclaration ts env [root p,ys,semi],.awaitUsing x k p tail⟩
    else ordinary visit .AwaitUsingDeclaration ts env [x,bindings,semi]
  | .production .AssignmentExpression ts env (x :: tail) =>
    assignment c budget visit .AssignmentExpression ts env [] x tail
  | .production .DestructuringAssignmentTarget ts env [x] =>
    assignment c budget visit .DestructuringAssignmentTarget ts env [] x []
  | .production .ForInOfStatement ts env [f,lp,x,op,rhs,rp,stmt] =>
    assignment c budget visit .ForInOfStatement ts env [f,lp] x [op,rhs,rp,stmt]
  | .production .ForInOfStatement ts env [f,aw,lp,x,op,rhs,rp,stmt] =>
    assignment c budget visit .ForInOfStatement ts env [f,aw,lp] x [op,rhs,rp,stmt]
  | .production nt ts env xs => ordinary visit nt ts env xs
  | leaf => .ok ⟨leaf,.unchanged⟩

def visit (c : Config) (budget : Nat) : Nat → Search c
  | 0, _ => .error .exhausted
  | depth+1, raw => step c budget (visit c budget depth) raw

end Refinement

/-- Fuel bounds the recursive search depth and each individual chart.
A miss makes no claim about other derivations, parsing failure or early
errors. An already complete tree needs no search. -/
def refineTree (c : Config) (raw : Node) (fuel : Nat) :
    Except Miss {tree : Node // FullyRefines c raw tree} := do
  if ready : fullyRefined raw then
    return ⟨raw,.unchanged,ready⟩
  let ⟨tree,sub⟩ ← Refinement.visit c fuel fuel raw
  if ready : fullyRefined tree then
    return ⟨tree,sub,ready⟩
  else throw .noWitness

theorem refine_complete (ready : fullyRefined raw = true) :
    refineTree c raw fuel = .ok ⟨raw,.unchanged,ready⟩ := by
  rw [refineTree,dite_eq_left ready]; rfl

theorem refined_ready (result : {tree : Node // FullyRefines c raw tree}) :
    runtimeCoversReady result.val = true := by
  rw [runtimeCoversReady_eq,Supplemental.normalize_complete result.property.complete]
  exact result.property.complete

/-- Restore original source spans only after all supplemental parses have
used their exact augmented token spans. The lexer and insertion witnesses
are those belonging to this primary parse. -/
def refineText (p : Parse c goal args ts)
    (lex : ASI.Lexed c goal args [] (goal == .Script || goal == .Module) [] gs source original marks)
    (steps : ASI.Steps c goal args [] original ts marks (ASI.roles .other p))
    (fuel : Nat) : Except Miss {tree : Node // ASI.RefinedText c goal args source tree} := do
  let ⟨tree,refined⟩ ← refineTree c (root p) fuel
  return ⟨ASI.restoreSpans marks tree,.parsed lex p steps refined⟩

end Ecma262.Grammar.Chart
