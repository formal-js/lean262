import Ecma262.Grammar.FunctionEarlyAuditParameters
import Ecma262.Grammar.Chart.Combined

namespace Checks.ParameterAlternatives
open Ecma262 Grammar SourceCode

variable {c : Config} {args : List Argument} {ts : Grammar.Stream}

/-- Match §15.1.1's second heading against the *production used*.
Ignore the bracketed parameters while retaining the comma terminal
and the FunctionRestParameter in either rest alternative. -/
def bareRule (r : Rule) : Bool :=
  match r.rhs with
  | [.call .FormalParameterList _] => true
  | _ => false

def bare (d : Parse c .FormalParameters args ts) : Bool :=
  match d with | .call (r := r) _ _ _ _ _ => bareRule r

private theorem byRule {r : Rule} {env : Env} {src : Grammar.Stream}
    (mem : r ∈ rulesFormalParameters)
    (sub : Derivation c (productions c) env r.rhs src []) (strict : Bool) :
    GeneratorDefinition.requiresUniqueParameters strict
      (.production .FormalParameters ts env sub.forest) =
    (strict || (bareRule r && !simpleParameters
      (.production .FormalParameters ts env sub.forest))) := by
  simp only [rulesFormalParameters,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · cases sub; cases strict <;> rfl
  all_goals
    cases sub with
    | call _ _ _ _ tail => cases tail; cases strict <;> rfl

/-- Invert all five generated alternatives, in every configuration.
Chaining computes simplicity on the child of a list followed by a
comma. It does not apply the early error from a sibling production. -/
theorem heading (d : Parse c .FormalParameters args ts) (strict : Bool) :
    GeneratorDefinition.requiresUniqueParameters strict (root d) =
      (strict || (bare d && !simpleParameters (root d))) := by
  cases d with
  | call mem _ sub _ last =>
    cases last
    exact byRule mem sub strict

/-- The chain production with the comma forwards both named queries
to precisely the same child. Only the heading for early errors differs. -/
theorem comma (us : Grammar.Stream) (env outer : Env) (xs : List Node) (t : Token) :
    let list := Node.production .FormalParameterList us env xs
    let plain := Node.production .FormalParameters us outer [list]
    let trailing := Node.production .FormalParameters (us ++ [t]) outer [list,.terminal [t]]
    boundNames plain = boundNames list ∧ boundNames trailing = boundNames list ∧
    simpleParameters plain = simpleParameters list ∧
    simpleParameters trailing = simpleParameters list ∧
    GeneratorDefinition.requiresUniqueParameters false plain = !simpleParameters list ∧
    GeneratorDefinition.requiresUniqueParameters false trailing = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Isolate duplicate-name detection from body collisions and locally
strict directives. On a non-simple duplicate list, the exact alternative
is decisive in the absence of inherited strictness and unique wrappers. -/
theorem duplicate (d : Parse c .FormalParameters args ts) (strict unique : Bool)
    {body : Node} {names : List JSString}
    (ordinary : hasUseStrictDirective body = false)
    (emptyScope : lexicallyDeclaredNames body = .ok [])
    (bound : boundNames (root d) = .ok names) (repeated : ¬names.Nodup)
    (nonSimple : simpleParameters (root d) = false) :
    checkParameters strict unique (root d) body =
      if strict || unique || bare d then .error .syntaxError else .ok () := by
  have clean : names.any ([] : List JSString).contains = false := by simp
  cases strict <;> cases unique <;> cases h : bare d <;>
    simp [checkParameters,ordinary,emptyScope,bound,heading,nonSimple,h,repeated,clean,
      Bind.bind,Except.bind,Pure.pure,Except.pure,throw,MonadExcept.throw] <;> rfl

private def repeated (tree : Node) (plain : Bool) : Bool :=
  tree.fold fun node below =>
    match node with
    | .production .FormalParameters .. =>
      match boundNames node with
      | .ok names => !(decide names.Nodup) && simpleParameters node == plain
      | _ => false
    | _ => below.any id

/-- Both outcomes require successful primary and supplemental parses
of the whole Script. Distinguish a source-level Syntax Error from any
other reason to decline the input. -/
private def scriptCheck (text : String) (expected : Bool) (plain := false) : Bool :=
  let src : Source := text.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)
  match Chart.Combined.read (Entry.script.config {}) .Script [] rfl src 200000 with
  | .ok (some tree) =>
    repeated tree.val plain && match SourceCode.check .script {} tree.val with
    | .ok () => expected
    | .error .syntaxError => !expected
    | _ => false
  | _ => false

private def forms : List String :=
  ["x, ...x", "x, x, ...y", "...[x, x]", "x = 0, x,"]

private def heads : List (String × String) :=
  [("function f",""), ("function* f",""),
   ("async function f",""), ("async function* f",""),
   ("0, function",";"), ("0, function*",";"),
   ("0, async function*",";"), ("0, async function* g",";"),
   ("(async function",");"), ("(async function f",");")]

-- Ordinary and parenthesized function expressions, plus declarations.
#guard forms.all fun ps => heads.all fun (head,tail) =>
  let source := head ++ "(" ++ ps ++ ") {}" ++ tail
  scriptCheck source true && scriptCheck ("'use strict'; " ++ source) false

-- Compare local strict directives, unique method parameters, and covered
-- arrow formals against the same parameter text.
#guard forms.all fun ps => scriptCheck ("function f(" ++ ps ++ ") { 'use strict'; }") false
#guard forms.all fun ps => scriptCheck ("({ m(" ++ ps ++ ") {} });") false
#guard forms.all fun ps => scriptCheck ("(" ++ ps ++ ") => {};") false
#guard forms.all fun ps => scriptCheck ("async (" ++ ps ++ ") => {};") false
#guard scriptCheck "function f(x = 0, x) {}" false
#guard scriptCheck "function f(x, x) {}" true true

end Checks.ParameterAlternatives
