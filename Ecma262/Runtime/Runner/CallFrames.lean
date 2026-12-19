module

public import Ecma262.Runtime.Runner.Frame
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- Only the call itself has a new context. Allocation, prototype
lookup, and interpreting the returned value take place in the caller. -/
def constructFrame (caller r : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (kind : ConstructorKind) (code : FunctionCode) (args : List Value) (nt : ObjectId) :
    Frame (ordinaryConstruct caller r fn slots kind code args nt) := by
  unfold ordinaryConstruct
  refine .expose _ ?_
  dsimp only
  split
  · refine .bind (.localRun _) (fun obj => ?_)
    refine .bind (.localRun _) (fun initial => ?_)
    refine .bind (.localRun _) (fun ctx => ?_)
    refine .bind (.localRun _) (fun env => ?_)
    exact .bind (.enter _ _) (fun _ => .localRun _)
  · refine .bind (.localRun _) (fun initial => ?_)
    refine .bind (.localRun _) (fun ctx => ?_)
    refine .bind (.localRun _) (fun env => ?_)
    exact .bind (.enter _ _) (fun _ => .localRun _)

def evalBodyFrame (r : Realm) (tree : Grammar.Node) (body : BodyCode)
    (strict direct legacyCatch : Bool) :
    Frame (evalScript r tree body strict direct legacyCatch) := by
  unfold evalScript
  refine .bind (.localRun _) (fun ctx => ?_)
  refine .bind (.localRun _) (fun lex => ?_)
  dsimp only
  split
  case' isFalse => split
  all_goals
    refine .bind (.localRun _) (fun vars => ?_)
    split <;> exact .bind (.localRun _) (fun _ => .enter _ _)

def evalFrame (r : Realm) (v : Value) (strict : Bool) (opts : ScriptSyntax.Options) :
    Frame (performEval r v strict true opts) := by
  unfold performEval
  refine .bind (.localRun _) (fun source => ?_)
  cases source with
  | none => exact .localRun _
  | some text =>
    refine .bind (.localRun _) (fun _ => ?_)
    refine .bind (.localRun _) (fun loc => ?_)
    refine .bind (.localRun _) (fun tree => ?_)
    dsimp only
    split
    · exact .localRun _
    refine .bind (.localRun _) (fun _ => ?_)
    split
    case isFalse => exact .localRun _
    split
    · exact .localRun _
    · split
      · exact .localRun _
      split
      · exact .localRun _
      · exact evalBodyFrame ..
    · exact .localRun _

end Ecma262.Runtime.Runner
