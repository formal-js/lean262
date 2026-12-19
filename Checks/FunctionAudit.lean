import Ecma262.Runtime.FunctionAudit
import Checks.LegacyFunctions
import Checks.Expression

namespace Checks.FunctionAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open ScriptSyntax
open Checks.Declarations (yieldTok awaitTok fn lp rp lb rb defTokens y a)
open Checks.LegacyFunctions (cfg)
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def colon : Token := {text := [58]}
def single := awaitTok :: colon :: defTokens
def double := yieldTok :: colon :: single

local macro "labelRule" part:term "leaving" tail:term : tactic =>
  `(tactic| refine Derivation.call (part := $part) (ts := $tail)
    (r := ⟨[],[.call .LabelledStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done)

local macro "singleLabel" tail:term : tactic =>
  `(tactic| (
    labelRule single leaving $tail
    prefixRule single leaving $tail
    refine Derivation.call (part := [awaitTok]) (ts := colon :: (defTokens ++ $tail))
      (r := ⟨[(.Await,false)],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp; rfl)
      (.word rfl .done) rfl (.word rfl ?_)
    refine Derivation.call (part := defTokens) (ts := $tail) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    prefixRule defTokens leaving $tail
    refine .word (t := fn) rfl ?_
    refine Derivation.call (part := [yieldTok]) (ts := lp :: rp :: lb :: rb :: $tail) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word rfl .done) rfl (.word rfl ?_)
    refine Derivation.call (part := []) (ts := rp :: lb :: rb :: $tail) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
    refine Derivation.call (part := []) (ts := rb :: $tail) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word rfl .done)
    prefixRule [] leaving (rb :: $tail)
    exact .skip .done
  ))

local macro "doubleLabel" tail:term : tactic =>
  `(tactic| (
    labelRule double leaving $tail
    prefixRule double leaving $tail
    refine Derivation.call (part := [yieldTok]) (ts := colon :: (single ++ $tail))
      (r := ⟨[(.Yield,false)],_,.always⟩) (.tail _ (.head _)) (by simp; rfl)
      (.word rfl .done) rfl (.word rfl ?_)
    prefixRule single leaving $tail
    singleLabel $tail
  ))

def tokens (two : Bool) := if two then double else single

/-- The generated blocks for `{ await: function yield(){} }` and
`{ yield: await: function yield(){} }`. -/
local macro "parseBlock" span:term : tactic =>
  `(tactic| (
    firstRule (lb :: ($span ++ [rb]))
    refine .word (t := lb) rfl (.take ?_)
    refine Derivation.call (part := $span) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word rfl .done)
    prefixRule $span leaving [rb]
  ))

def inBlock (two : Bool) : Parse cfg .Block [] (lb :: (tokens two ++ [rb])) := by
  cases two
  · parseBlock single
    singleLabel [rb]
  · parseBlock double
    doubleLabel [rb]

def top (two : Bool) : Parse cfg .Script [] (tokens two) := by
  cases two
  · firstRule single
    refine .take ?_
    iterate 3 firstRule single
    singleLabel ([] : Stream)
  · firstRule double
    refine .take ?_
    iterate 3 firstRule double
    doubleLabel ([] : Stream)

def locals (r : Realm) (node : Node) : Syntax.Translation (List JSString) :=
  match translateBody {r with browser := true} cfg {} node with
  | .ok (.block _ names) => .ok names
  | _ => .error (.unsupported node.symbol)

/-- No declaration is instantiated for the doubly labelled function in
a block. An immediately labelled declaration still binds in that block. -/
theorem block_scope (r : Realm) (two : Bool) :
    lexicallyDeclaredNames (root (inBlock two)) = .ok (if two then [] else [y]) ∧
    varDeclaredNames (root (inBlock two)) = .ok [] ∧
    locals r (root (inBlock two)) = .ok (if two then [] else [y]) := by
  cases two <;> exact ⟨rfl,rfl,rfl⟩

theorem top_scope (r : Realm) (two : Bool) :
    varDeclaredNames (root (top two)) = .ok [y] ∧
    (scriptBody {r with browser := true} {} (top two)).map (fun s => s.variables.flatMap IR.VarDecl.names) = .ok [y] ∧
    (scriptBody {r with browser := true} {} (top two)).map ScriptBody.legacySites = .ok [] := by
  cases two <;> exact ⟨rfl,rfl,rfl⟩

open Checks.Declarations (letTok letTokens semi)

/-- A labelled declaration followed by a lexical declaration, constructed
through the recursive StatementList production instead of joining trees. -/
def mixed : Parse cfg .Block [] (lb :: (single ++ letTokens ++ [rb])) := by
  firstRule (lb :: (single ++ letTokens ++ [rb]))
  refine .word (t := lb) rfl (.take ?_)
  refine Derivation.call (part := single ++ letTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := single) (ts := letTokens ++ [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · prefixRule single leaving (letTokens ++ [rb])
    singleLabel (letTokens ++ [rb])
  refine Derivation.call (part := letTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := letTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule letTokens leaving [rb]
  refine Derivation.call (part := [letTok]) (ts := [awaitTok,semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl ?_
  refine Derivation.call (part := [awaitTok]) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [awaitTok] leaving [semi,rb]
  exact Derivation.call (part := [awaitTok]) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word rfl .done) rfl (.skip .done)

theorem mixed_order (r : Realm) :
    lexicallyDeclaredNames (root mixed) = .ok [y,a] ∧
    locals r (root mixed) = .ok [y,a] := ⟨rfl,rfl⟩

/-- Interleaved list items must be instantiated in source order. The
top-level var view still keeps only the function and ordinary variables. -/
theorem mixed_declarations (make : IR.FunctionDecl) (env : EnvId)
    (x : JSString) (web : Bool) :
    let f : ScriptBody := {code := .empty,variables := [.function y make]}
    let lexical : ScriptBody := {code := .empty,lexical := [⟨a,true⟩]}
    let vars : ScriptBody := {code := .empty,variables := [.binding [x]]}
    let items := ScriptBody.list [f,vars,lexical]
    blockNames items = [y,a] ∧
    blockVars items = [.binding [x]] ∧
    items.variables = [.function y make,.binding [x]] ∧
    blockDeclarationInstantiation env ((blockDecls items).map IR.BlockDecl.denote) web =
      blockDeclarationInstantiation env [.function y make.instantiate,.lexical [a] true] web :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem initialized_loop (name : JSString) (rhs init : Syntax.Expr)
    (make : IR.FunctionDecl) (label : JSString) :
    let fn : ScriptBody := {code := .empty,variables := [.function y make]}
    (initializedForIn name init rhs (fn.withLabel label)).variables = [.binding [name]] := rfl

end Checks.FunctionAudit
