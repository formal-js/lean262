module

public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.ParseDecision

@[expose] public section

namespace Ecma262.Runtime.ScriptSyntax
open Grammar

/-- Use the same translator as Script, including function expressions,
templates and assignment patterns, after discharging every cover.
For fragments of a shared parse, basePath locates this occurrence in
the enclosing tree. Re-evaluations of one occurrence keep that path. -/
def translateExpression (r : Realm) (opts : Options) (cfg : Config) (tree : Node)
    (basePath : List Nat := []) :
    Syntax.Translation Evaluation := do
  let c := {cfg with strict := cfg.strict || cfg.moduleGoal, annexB := cfg.annexB || r.browser}
  match SourceCode.checkTree c {sourceFeatures r opts with annexB := c.annexB} tree with
  | .error .syntaxError => throw .syntaxError
  | .error .stringLimit => throw .stringLimit
  | .error (.invalidTree nt) => throw (.unsupported nt)
  | .ok () => pure PUnit.unit
  let .expr x ← translateBody r c opts tree basePath | throw (.unsupported tree.symbol)
  return x.eval r

def expressionRefined (r : Realm) (opts : Options) (d : Parse c .Expression args tokens)
    (tree : Node) (_ : FullyRefines c (root d) tree)
    (basePath : List Nat := []) : Syntax.Translation Evaluation :=
  translateExpression r opts c tree basePath

/-- A fresh parse creates fresh TemplateLiteral sites. Set the root on
the running context so closures created by the expression inherit it too.
On resumption, keep the live stack and all changes except the temporary
root, including when the expression completed abruptly. -/
def withFreshTemplateRoot (p : Program α) : Program α := do
  let ctx :: _ ← Program.issue .contexts | required none
  let root ← freshTemplateRoot
  Program.issue (.replaceTop {ctx with templateRoot := root})
  let outcome ← p.capture
  if let resumed :: _ ← Program.issue .contexts then
    if resumed.templateRoot == root then
      Program.issue (.replaceTop {resumed with templateRoot := ctx.templateRoot})
  Program.endWith outcome

theorem withFreshTemplateRoot_restores {δ : Dispatch} {h h' : Heap} {ctx resumed : ExecutionContext}
    {rest stack : ContextStack} {p : Program α} {result : Outcome α}
    (initial : h.contexts = ctx :: rest)
    (run : Runs δ {h with dynamicRootCount := h.dynamicRootCount + 1,
                          contexts := {ctx with templateRoot := 2*h.dynamicRootCount+1} :: rest} p
      {h' with contexts := {resumed with templateRoot := 2*h.dynamicRootCount+1} :: stack} result) :
    Runs δ h (withFreshTemplateRoot p)
      {h' with contexts := {resumed with templateRoot := ctx.templateRoot} :: stack} result := by
  refine .step .contexts ?_
  rw [initial]
  refine .step .newTemplateRoot (.step .replaceTop ?_)
  simp only [initial, List.tail_cons]
  apply Runs.bind_normal run.capture
  refine .step .contexts ?_
  simp only [Program.bind,beq_self_eq_true,ite_true]
  exact .step .replaceTop .done

/-- A caller evaluating an expression in a syntactic context supplies its
grammar flags, strict mode and surrounding execution context. -/
def evaluateExpression (r : Realm) (opts : Options) (cfg : Config) (args : List Argument)
    (source : Source) : Evaluation := do
  let c := {cfg with annexB := cfg.annexB || r.browser}
  let some tree ← Program.issue (.parse c .Expression args source) | .raise .syntaxError
  validateLiterals c.annexB tree
  match translateExpression r opts c tree with
  | .error gap => syntaxFailure gap
  | .ok p => if tree.contains .TemplateLiteral then withFreshTemplateRoot p else p

end Ecma262.Runtime.ScriptSyntax
