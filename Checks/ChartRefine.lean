import Ecma262.Grammar.Chart.Refine

namespace Checks.ChartRefine
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

theorem unchanged (c : Config) (raw : Node) (ready : fullyRefined raw = true) :
    refineTree c raw 0 = .ok ⟨raw,.unchanged,ready⟩ := refine_complete ready

theorem sound (result : {tree : Node // FullyRefines c raw tree}) :
    result.val.span = raw.span ∧
    result.val.children.map Node.span = raw.children.map Node.span ∧
    runtimeCoversReady result.val = true :=
  ⟨result.property.refines.span.symm,result.property.refines.childSpans.symm,refined_ready result⟩

private def token (word : String) : Token :=
  ⟨word.toList.map (fun ch => ⟨ch.toNat, by
    have h := ch.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change ch.val.toNat < 1114112
    omega⟩),false,[]⟩

/-- Parse whole token spans first. In each positive cover test the primary
parse still has work to do. The search must produce the requested goals
and a tree ready for execution. -/
private def resolved (goal : NT) (words : List String) (expected : List NT)
    (args : List Argument := []) : Bool :=
  match parse {} goal args (words.map token) 200000 with
  | .error _ => false
  | .ok p =>
    !fullyRefined (root p) &&
    match refineTree {} (root p) 200000 with
    | .error _ => false
    | .ok result => runtimeCoversReady result.val && expected.all result.val.contains

#guard resolved .PrimaryExpression ["(","x",")"] [.ParenthesizedExpression]
#guard resolved .ArrowParameters ["(","x",",",")"] [.ArrowFormalParameters]
#guard resolved .CallExpression ["f","(","x",")"] [.CallMemberExpression]
#guard resolved .AsyncArrowFunction ["async","(","x",")","=>","(","x",")"]
  [.AsyncArrowHead,.ParenthesizedExpression]
#guard resolved .UnaryExpression ["await","x"] [.AwaitExpression] [.on .Await]
#guard resolved .AwaitUsingDeclaration ["await","using","x","=","(","a",")",";"]
  [.AwaitUsingDeclarationHead,.ParenthesizedExpression] [.on .Await]
#guard resolved .AssignmentExpression ["[","x","]","=","(","a",")"]
  [.AssignmentPattern,.ParenthesizedExpression]
#guard resolved .ForInOfStatement ["for","(","[","x","]","in","a",")",";"] [.AssignmentPattern]
#guard resolved .ForInOfStatement ["for","(","{","x","}","of","a",")",";"] [.AssignmentPattern]
#guard resolved .ForInOfStatement ["for","await","(","[","x","]","of","a",")",";"]
  [.AssignmentPattern] [.on .Await]
#guard resolved .DestructuringAssignmentTarget ["{","x","}"] [.AssignmentPattern]
#guard resolved .AssignmentExpression ["[","[","x","]","]","=","a"]
  [.ArrayAssignmentPattern,.DestructuringAssignmentTarget]
#guard resolved .Script ["(","f","(","(","x",")",")",")",";"]
  [.ParenthesizedExpression,.CallMemberExpression]
#guard resolved .ArrowParameters ["(",")"] [.ArrowFormalParameters]

/-- The same empty parentheses used in a grouping context give a miss.
This check does not assert that all completions are impossible. -/
private def miss : Bool :=
  match parse {} .PrimaryExpression [] (["(",")"].map token) 200000 with
  | .error _ => false
  | .ok p =>
    match refineTree {} (root p) 0, refineTree {} (root p) 200000 with
    | .error .exhausted, .error .noWitness => true
    | _, _ => false

#guard miss

private def trivia : Bool :=
  let ts := [token "(",{ token "x" with lineBefore := true, leading := [10] },token ")"]
  match parse {} .PrimaryExpression [] ts 200000 with
  | .error _ => false
  | .ok p =>
    match refineTree {} (root p) 200000 with
    | .error _ => false
    | .ok result =>
      match result.val.children with
      | [child] => child.symbol == some .ParenthesizedExpression && decide (child.span = ts)
      | _ => false

#guard trivia

end Checks.ChartRefine
