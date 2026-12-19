import Ecma262.Grammar.Chart.Refine.Total

namespace Checks.RefineTotal
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

theorem independent (c : Config) (raw tree : Node) (a b : Nat) :
    tree ∈ (totalRefinements c raw a).val ↔ tree ∈ (totalRefinements c raw b).val :=
  ((totalRefinements c raw a).property tree).trans
    ((totalRefinements c raw b).property tree).symm

/-- Fully exhausted means every legal refinement has a genuine pending
obligation somewhere in its output tree. -/
theorem no_alternative (c : Config) (raw : Node) (fast : Nat) :
    (totalRefinements c raw fast).val = [] ↔
      ∀ tree, Refines c raw tree → ∃ path request, Supplemental.Pending tree path request :=
  totalRefinements_empty c raw fast

theorem all_ready (c : Config) (raw : Node) (fast : Nat) (tree : Node)
    (mem : tree ∈ (totalRefinements c raw fast).val) :
    runtimeCoversReady tree = true ∧ tree.span = raw.span ∧
      tree.children.map Node.span = raw.children.map Node.span := by
  have full := ((totalRefinements c raw fast).property tree).mp mem
  exact ⟨refined_ready ⟨tree,full⟩,full.refines.span.symm,full.refines.childSpans.symm⟩

theorem agrees_with_success (c : Config) (raw : Node) (fuel fast : Nat)
    (out : {tree : Node // FullyRefines c raw tree})
    (_success : refineTree c raw fuel = .ok out) :
    out.val ∈ (totalRefinements c raw fast).val :=
  ((totalRefinements c raw fast).property _).mpr out.property

theorem decision (c : Config) (raw : Node) (fast : Nat) :
    @decide _ (decideRefinement c raw fast) = false ↔ Supplemental.Exhausted c raw :=
  decide_eq_false_iff_not.trans Supplemental.exhausted_iff.symm

private def token (word : String) : Token :=
  ⟨word.toList.map (fun ch => ⟨ch.toNat, by
    have h := ch.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change ch.val.toNat < 1114112
    omega⟩),false,[]⟩

/-- Primary parsing must succeed even in the negative cases. Then use
only the total supplemental enumeration to distinguish them. -/
private def exampleResult (goal : NT) (words : List String) (expect : Option (List NT))
    (args : List Argument := []) (fast : Nat := 200000) : Bool :=
  match parse {} goal args (words.map token) 200000 with
  | .error _ => false
  | .ok p =>
    let xs := (totalRefinements {} (root p) fast).val
    match expect with
    | none => xs.isEmpty
    | some goals => !xs.isEmpty && xs.all fun tree =>
        runtimeCoversReady tree && goals.all tree.contains

#guard exampleResult .PrimaryExpression ["(",")"] none [] 0
#guard exampleResult .PrimaryExpression ["(","x",",",")"] none
#guard exampleResult .PrimaryExpression ["(","x",")"] (some [.ParenthesizedExpression]) [] 0
#guard exampleResult .ArrowParameters ["(",")"] (some [.ArrowFormalParameters])
#guard exampleResult .ArrowParameters ["(","x",",",")"] (some [.ArrowFormalParameters])
#guard exampleResult .PrimaryExpression ["x"] (some [.IdentifierReference])
#guard exampleResult .Script ["(","f","(","(","x",")",")",")",";"]
  (some [.ParenthesizedExpression,.CallMemberExpression])
#guard exampleResult .AsyncArrowFunction ["async","(","x",")","=>","(","x",")"]
  (some [.AsyncArrowHead,.ParenthesizedExpression])
#guard exampleResult .UnaryExpression ["await","x"] (some [.AwaitExpression]) [.on .Await]
#guard exampleResult .AwaitUsingDeclaration ["await","using","x","=","(","a",")",";"]
  (some [.AwaitUsingDeclarationHead,.ParenthesizedExpression]) [.on .Await]
#guard exampleResult .AssignmentExpression ["[","[","x","]","]","=","a"]
  (some [.ArrayAssignmentPattern,.DestructuringAssignmentTarget])
#guard exampleResult .ForInOfStatement ["for","(","[","x","]","in","a",")",";"]
  (some [.AssignmentPattern])
#guard exampleResult .ForInOfStatement ["for","await","(","{","x","}","of","a",")",";"]
  (some [.ObjectAssignmentPattern]) [.on .Await]

private def group (ts : Stream) (xs : List Node) : Node :=
  .production .PrimaryExpression [] (fun _ => false)
    [.production .CoverParenthesizedExpressionAndArrowParameterList ts (fun _ => false) xs]

/-- The outer recorded span is intentionally empty. It is the exact
child span, including its trivia, that must be reparsed. A malformed
descendant inside the discarded cover must be ignored. -/
private def spanCheck : Bool :=
  let ts := [token "(",{token "x" with lineBefore := true,leading := [10]},token ")"]
  let bad := group [token "(",token ")"] []
  let xs := (totalRefinements {} (group ts [bad])).val
  !xs.isEmpty && xs.all fun tree =>
    match tree.children with
    | [x] => x.symbol == some .ParenthesizedExpression && decide (x.span = ts)
    | _ => false

#guard spanCheck

/- Refines has no constructor that replaces children of lexical tokens. -/
#guard (totalRefinements {} (.token .IdentifierName (token "x")
  [group [token "(",token "x",token ")"] []])).val.isEmpty

end Checks.RefineTotal
