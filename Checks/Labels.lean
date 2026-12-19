import Ecma262.Grammar.Labels

namespace Checks.Labels
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def cont : Token := {text := [99,111,110,116,105,110,117,101]}
def yieldToken : Token := {text := [121,105,101,108,100]}
def semi : Token := {text := [59]}
def yieldName : JSString := ⟨[121,105,101,108,100],by decide⟩

def parsedContinue : Parse {} .ContinueStatement [] [cont,yieldToken,semi] := by
  refine Derivation.call (part := [cont,yieldToken,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [yieldToken]) (ts := [semi])
    (r := ⟨[(.Yield,false)],[.word [121,105,101,108,100]],.always⟩)
    (.tail _ (.head _)) ?_ (.word rfl .done) rfl (.word rfl .done)
  intro p b h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem parsed_target (active pending : List JSString) :
    containsUndefinedContinueTarget (root parsedContinue) active pending =
      !active.contains yieldName := by rfl

def prod (nt : NT) (xs : List Node) : Node :=
  .production nt (xs.flatMap Node.span) (fun _ => false) xs

def word (ps : List CodePoint) : Node := .terminal [{text := ps}]

def ident (ps : List CodePoint) : Node :=
  let start := Node.production .IdentifierStart (input ps) (fun _ => false) []
  prod .LabelIdentifier [prod .Identifier [.token .IdentifierName {text := ps} [start]]]

def dollar := ident [36]
def escaped := ident [92,117,48,48,50,52]
def yieldLabel := prod .LabelIdentifier [.terminal [yieldToken]]

def labelled (name body : Node) :=
  prod .Statement [prod .LabelledStatement [name,word [58],prod .LabelledItem [body]]]

def loop (body : Node) :=
  prod .Statement [prod .BreakableStatement [prod .IterationStatement [
    prod .ForStatement [word [102,111,114],word [40],word [59],word [59],word [41],body]]]]

def item (s : Node) := prod .StatementListItem [s]
def stmts (s : Node) := prod .StatementList [item s]
def block (s : Node) := prod .Statement [prod .BlockStatement [
    prod .Block [word [123],stmts s,word [125]]]]
def empty := prod .Statement [prod .EmptyStatement [word [59]]]
def jump (name : Option Node) := prod .Statement [prod .BreakStatement
  ([word [98,114,101,97,107]] ++ name.toList ++ [word [59]])]
def continuing := prod .Statement [root parsedContinue]
def plainContinue := prod .Statement [prod .ContinueStatement [.terminal [cont],.terminal [semi]]]
def switched (s : Node) := prod .Statement [prod .BreakableStatement [prod .SwitchStatement [
  word [115,119,105,116,99,104],word [40],prod .Expression [],word [41],
  prod .CaseBlock [word [123],prod .DefaultClause [word [100,101,102,97,117,108,116],
    word [58],stmts s],word [125]]]]]

theorem same_string :
    identifierStringValue dollar = identifierStringValue escaped ∧
    containsDuplicateLabels (labelled dollar (block (labelled escaped empty))) [] = true ∧
    validLabelsFor {} (labelled dollar (jump (some escaped))) = true := by decide +kernel

theorem siblings_not_duplicates :
    validLabels (prod .StatementList [stmts (labelled dollar empty),
      item (labelled escaped empty)]) = true := by decide +kernel

theorem only_iteration_targets :
    validLabelsFor {} (labelled yieldLabel (labelled dollar (loop continuing))) = true ∧
    validLabels (labelled yieldLabel (block (loop continuing))) = false ∧
    validLabels (labelled yieldLabel (loop (block (switched continuing)))) = true ∧
    validLabels (labelled yieldLabel (switched (loop continuing))) = false := by decide +kernel

theorem plain_jumps :
    validLabels (jump none) = false ∧ validLabels (switched (jump none)) = true ∧
    validLabels (switched plainContinue) = false ∧ validLabels (loop plainContinue) = true ∧
    validLabels (loop (jump (some dollar))) = false := by decide +kernel

theorem separate_scopes :
    let body := prod .FunctionBody [prod .FunctionStatementList [stmts (jump (some dollar))]]
    let fn := prod .FunctionDeclaration [body]
    validLabels (labelled dollar fn) = true ∧ validLabels body = false ∧
    validLabels (prod .ClassStaticBlockStatementList [stmts plainContinue]) = false := by
  decide +kernel

theorem annex_b :
    let f := labelled yieldLabel (labelled dollar (prod .FunctionDeclaration []))
    isLabelledFunction f = true ∧ isLabelledFunction (block f) = false ∧
    validLabelsFor {} f = false ∧ validLabelsFor {annexB := true} f = true ∧
    validLabelsFor {annexB := true, strict := true} f = false ∧
    validLabelsFor {annexB := true} (loop f) = false ∧
    validLabelsFor {annexB := true} (loop (block f)) = true := by decide +kernel

theorem module_and_try :
    let guarded := prod .Statement [prod .TryStatement [word [116,114,121],
      prod .Block [word [123],word [125]],prod .Catch [word [99,97,116,99,104],
        prod .Block [word [123],stmts (jump (some dollar)),word [125]]],
      prod .Finally [word [102,105,110,97,108,108,121],
        prod .Block [word [123],stmts (labelled escaped empty),word [125]]]]]
    let modItems := prod .ModuleItemList [prod .ModuleItem [item (labelled dollar guarded)]]
    containsUndefinedBreakTarget guarded [] = true ∧
    containsUndefinedBreakTarget modItems [] = false ∧
    containsDuplicateLabels modItems [] = true := by decide +kernel

theorem labelled_functions_in_substatements :
    let f := labelled dollar (prod .FunctionDeclaration [])
    let cfg : Config := {annexB := true}
    validLabelsFor cfg (prod .IfStatement [word [105,102],word [40],prod .Expression [],
      word [41],empty,word [101,108,115,101],f]) = false ∧
    validLabelsFor cfg (prod .WhileStatement [word [119,104,105,108,101],word [40],
      prod .Expression [],word [41],f]) = false ∧
    validLabelsFor cfg (prod .DoWhileStatement [word [100,111],f,word [119,104,105,108,101],
      word [40],prod .Expression [],word [41],word [59]]) = false ∧
    validLabelsFor cfg (prod .WithStatement [word [119,105,116,104],word [40],
      prod .Expression [],word [41],f]) = false := by decide +kernel

end Checks.Labels
