import Ecma262.Runtime.Script
import Ecma262.Runtime.LegacyFunctions
import Checks.Declarations

namespace Checks.LegacyFunctions
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Grammar.LegacyFunctions (Site candidates validBlock)
open Ecma262.Runtime.LegacyFunctions
open Checks.Declarations (join word block stmtList bind varStmt fn yieldTok awaitTok
  semi lp rp lb rb letTok defTokens functionList y a pattern)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def src := lb :: (defTokens ++ [rb])
def cfg : Config := {annexB := true}

/-- { function yield(){} } in non-strict script code. -/
def parsed : Parse cfg .Script [] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 5 refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine Derivation.call (part := defTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := defTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  iterate 2 refine Derivation.call (part := defTokens) (ts := [rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := defTokens) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [yieldTok]) (ts := [lp,rp,lb,rb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl .done) rfl (.word rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := [rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def path := [0,0,0,0,1,0,0,0,0,0,0]

theorem real_candidate :
    candidates (root parsed) = .ok [⟨path,y⟩] ∧
    forCode (root parsed) true [8,4] = .ok [⟨path ++ [8,4],y⟩] ∧
    forCode (root parsed) false = .ok [] := ⟨rfl,rfl,rfl⟩

def asBlock (stmts : Node) := join .Statement [join .BlockStatement [block stmts]]
def script (stmts : Node) := join .Script [join .ScriptBody [stmts]]
def functionBody (stmts : Node) := join .FunctionBody [join .FunctionStatementList [stmts]]
def append (stmts next : Node) := join .StatementList [stmts,join .StatementListItem [next]]
def letDecl (t : Token) := join .LexicalDeclaration [join .LetOrConst [.terminal [letTok]],
  join .BindingList [join .LexicalBinding [bind t]],.terminal [semi]]
def localY := join .Declaration [letDecl yieldTok]
def f := root functionList
def fnDecl (t : Token) (body : Node) := join .FunctionDeclaration [
  .terminal [fn],bind t,.terminal [lp],join .FormalParameters [],.terminal [rp],
  .terminal [lb],body,.terminal [rb]]
def ordinary (d : Node) := join .Declaration [join .HoistableDeclaration [d]]
def emptyBody := join .FunctionBody [join .FunctionStatementList []]
def yieldFn := fnDecl yieldTok emptyBody
def deferred := asBlock f
def siteNames (tree : Node) := (candidates tree).map (List.map Site.name)

theorem script_and_function :
    siteNames (script f) = .ok [] ∧
    siteNames (script (append f deferred)) = .ok [y] ∧
    siteNames (script (append (stmtList (varStmt yieldTok)) deferred)) = .ok [y] ∧
    siteNames (script (append (stmtList localY) deferred)) = .ok [] ∧
    siteNames (functionBody (append (stmtList localY) deferred)) = .ok [] ∧
    siteNames (functionBody (stmtList deferred)) = .ok [y] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem scope_boundary :
    let nested := ordinary (fnDecl awaitTok (functionBody (stmtList deferred)))
    siteNames (script (stmtList nested)) = .ok [] ∧
    siteNames (script (stmtList (asBlock (stmtList nested)))) = .ok [a] ∧
    siteNames (script (stmtList (asBlock (append (stmtList localY) deferred)))) = .ok [] ∧
    siteNames (script (append (stmtList (asBlock (stmtList localY))) deferred)) = .ok [y] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem duplicate_replacement :
    let same := append f (ordinary yieldFn)
    validBlock (block same) true = .ok true ∧
    validBlock (block same) false = .ok false ∧
    validBlock (block (append f localY)) true = .ok false ∧
    validBlock (block (append f (varStmt yieldTok))) true = .ok false ∧
    siteNames (script (stmtList (asBlock same))) = .ok [] ∧
    siteNames (script (append (stmtList deferred) deferred)) = .ok [y,y] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def switched (first last : Node) := join .Statement [join .BreakableStatement [
  join .SwitchStatement [word [115,119,105,116,99,104],word [40],join .Expression [],word [41],
    join .CaseBlock [word [123],join .CaseClauses [join .CaseClause
      [word [99,97,115,101],join .Expression [],word [58],first]],
      join .DefaultClause [word [100,101,102,97,117,108,116],word [58],last],word [125]]]]]

theorem shared_case_scope :
    siteNames (script (stmtList (switched f f))) = .ok [] ∧
    siteNames (script (stmtList (switched f (stmtList (ordinary (fnDecl awaitTok emptyBody)))))) =
      .ok [y,a] ∧
    siteNames (script (stmtList (switched (stmtList localY) (stmtList deferred)))) = .ok [] :=
  ⟨rfl,rfl,rfl⟩

def ifArm := join .Statement [join .IfStatement
  [word [105,102],word [40],join .Expression [],word [41],yieldFn]]

theorem synthetic_blocks :
    siteNames (script (stmtList ifArm)) = .ok [y] ∧
    siteNames (script (append (stmtList localY) ifArm)) = .ok [] ∧
    siteNames (script (append (stmtList ifArm) ifArm)) = .ok [y,y] := ⟨rfl,rfl,rfl⟩

def loop (head : Node) := join .Statement [join .BreakableStatement [join .IterationStatement [head]]]
def forLet (t : Token) := loop (join .ForStatement [word [102,111,114],word [40],letDecl t,
  word [59],word [41],deferred])
def forOf (t : Token) := loop (join .ForInOfStatement [word [102,111,114],word [40],
  join .ForDeclaration [join .LetOrConst [.terminal [letTok]],join .ForBinding [bind t]],
  word [111,102],join .AssignmentExpression [],word [41],deferred])

theorem loop_headers :
    siteNames (script (stmtList (forLet yieldTok))) = .ok [] ∧
    siteNames (script (stmtList (forLet awaitTok))) = .ok [y] ∧
    siteNames (script (stmtList (forOf yieldTok))) = .ok [] ∧
    siteNames (script (stmtList (forOf awaitTok))) = .ok [y] := ⟨rfl,rfl,rfl,rfl⟩

def caught (param : Node) := script (stmtList (join .Statement [join .TryStatement
  [word [116,114,121],join .Block [word [123],word [125]],join .Catch [
    word [99,97,116,99,104],word [40],join .CatchParameter [param],word [41],
    block (stmtList deferred)]]]))

theorem catch_exception :
    siteNames (caught (bind yieldTok)) = .ok [y] ∧
    candidates (caught (bind yieldTok)) [] false = .ok [] ∧
    siteNames (caught (join .BindingPattern [root pattern])) = .ok [] := ⟨rfl,rfl,rfl⟩

/-- Integration with the actual script translator. No ordinary var
declaration is added to VarScopedDeclarations by the rewrite. -/
theorem translated (r : Realm) :
    (ScriptSyntax.translatedScript {r with browser := true} {} cfg (root parsed)).map
      (fun b => (b.legacySites,b.variables.flatMap IR.VarDecl.names)) = .ok ([⟨path,y⟩],[]) := by
  rfl

variable {δ : Dispatch} {h h₁ h₂ : Heap} {ctx : ExecutionContext}
  {vars lex : EnvId} {r : Realm}

theorem no_sites :
    functionInstantiation vars [] [] [] = .done () ∧
    globalInstantiation vars [] [] = .done () ∧
    evalInstantiation r vars lex [] [] = .done () := ⟨rfl,rfl,rfl⟩

theorem distinct_rules :
    functionInstantiation vars [y] [] [⟨path,y⟩] = activate [] ∧
    functionInstantiation vars [] [y] [⟨path,y⟩] = activate [path] ∧
    functionInstantiation vars [] [] [⟨path,lit "arguments"⟩] = activate [path] ∧
    functionInstantiation vars [] [y] [⟨[1],y⟩,⟨[2],y⟩] = activate [[1],[2]] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem create_once (create : Runs δ h (createBinding vars y (.mutableBinding false)) h₁ (.ok ()))
    (init : Runs δ h₁ (initializeBinding vars y .undefined) h₂ (.ok ()))
    (frames : h₂.contexts = ctx :: rest) :
    Runs δ h (functionInstantiation vars [] [] [⟨[1],y⟩,⟨[2],y⟩])
      {h₂ with contexts := {ctx with legacyFunctions := [[1],[2]]} :: rest} (.ok ()) := by
  apply Runs.bind_normal (h' := h₂) (a := ([y],([[1],[2]] : List (List Nat))))
  · apply Runs.bind_normal (h' := h₂) (a := ForInStep.yield ([y],([[1]] : List (List Nat))))
    · apply Runs.bind_normal create
      apply Runs.bind_normal init
      exact .done
    exact .done
  refine .step .contexts ?_
  simp only [Program.bind,frames]
  refine .step .replaceTop ?_
  simp only [frames,List.tail_cons]
  exact .done

theorem inactive (top : h.contexts.head? = some ctx) (off : ctx.legacyFunctions.contains path = false) :
    Runs δ h (evaluate path y) h (.ok (.normal none)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,off]
  exact .done

theorem copy_current (top : h.contexts.head? = some ctx) (on : ctx.legacyFunctions.contains path)
    (varEnv : ctx.variableEnv = some vars) (lexical : ctx.lexical = some lex)
    (read : Runs δ h (getBindingValue lex y false) h₁ (.ok v))
    (write : Runs δ h₁ (setMutableBinding vars y v false) h₂ (.ok ())) :
    Runs δ h (evaluate path y) h₂ (.ok (.normal none)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,on,varEnv,lexical]
  refine .step .resolve (.step .resolve ?_)
  apply Runs.bind_normal read
  apply Runs.bind_normal write
  exact .done

/-- Even an existing declared var must not suppress the can-declare
check. A proxy trap may throw before the site can be activated. -/
theorem global_proxy_abrupt (global : h.envs vars = some (.global g))
    (free : hasLexicalDeclaration g y = false)
    (trap : Executes δ h (.invoke g.object.object (.own (.str y))) h₁ (.error err)) :
    Runs δ h (globalInstantiation vars [y] [⟨path,y⟩]) h₁ (.error err) := by
  refine .step (.readEnv global) ?_
  simp only [Program.bind,free]
  exact .step trap .done

def shadow (vars : EnvId) (isCatch : Bool) : Environment :=
  .declarative { (Declarative.create (some vars)).put y
    (some ⟨.mutableBinding false,some .undefined⟩) with isCatch }

theorem eval_scope (ne : lex ≠ vars) (isCatch legacy : Bool)
    (record : h.envs lex = some (shadow vars isCatch)) :
    Runs δ h (evalShadowed r vars lex y legacy) h (.ok (!(legacy && isCatch))) := by
  refine .loop (.more (h' := h) (next := (vars,!(legacy && isCatch))) ?_ (.stop ?_)) .done
  · simp only [beq_eq_false_iff_ne.mpr ne]
    refine .step (.readEnv record) ?_
    cases legacy <;> cases isCatch <;> exact .step .resolve .done
  · simp only [beq_self_eq_true]
    exact .done

end Checks.LegacyFunctions
