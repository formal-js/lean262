import Ecma262.Runtime.ArrowAudit
import Ecma262.Runtime.RealmLayout
import Ecma262.Grammar.Chart.Refine
import Checks.Arrow

namespace Checks.ArrowAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.ArrowAudit ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A theorem about actual allocation with the source and parameter
tree supplied by the checked supplemental parse of () => {}. -/
theorem empty_block (r : Realm) (ctx : ExecutionContext) (env : EnvId) (h : Heap)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (fn : ObjectId) (fresh : h.objects fn = none) :
    let tree := Arrow.refinedTree
    let t := OrdinaryFunctionSyntax.mk (sourceText Arrow.src)
      (tree.children[0]?.getD tree) (tree.children[2]?.getD tree) false false [] {}
    let after := installed h ctx env t fn JSString.empty
    (∃ e, translateBody r {} {} tree = .ok (.expr e) ∧
      Runs (ecmaDispatch r) h (e.eval r) after (.ok (.value (.object fn)))) ∧
    after.objects fn = some (cell h ctx env t JSString.empty) ∧
    (cell h ctx env t JSString.empty).base.prototype = some ctx.realm.functionProto ∧
    (cell h ctx env t JSString.empty).constructor = false := by
  intro tree t after
  refine ⟨⟨arrowExpression t,rfl,(evaluation t).mpr ?_⟩,Heap.get_set ..,rfl,rfl⟩
  exact ⟨fn,⟨ctx,env,JSString.empty,top,lexical,fresh,rfl,rfl⟩,rfl⟩

theorem restored (mask : List Bool) :
    HasShape .ArrowFunction (ASI.restoreSpans mask Arrow.refinedTree) :=
  generated Arrow.actual (.inl rfl) ⟨Arrow.valid,rfl⟩ mask

theorem absent_symbol (h : Heap) (k : SymbolId) (no : h.symbolDescriptions k = none) :
    nameUnits h (.inl (.sym k)) = [] := by simp [nameUnits,no]

theorem present_symbol (h : Heap) (k : SymbolId) (found : h.symbolDescriptions k = some s) :
    nameUnits h (.inl (.sym k)) = 91 :: (s.val ++ [93]) := by simp [nameUnits,found]

private def token (word : String) : Token :=
  ⟨word.toList.map (fun ch => ⟨ch.toNat, by have := ch.valid; change ch.val.toNat < 1114112; omega⟩),false,[]⟩

private def realm := RealmLayout.realm {
    web := ⟨false,fun _ => false⟩
    roundUp := fun _ _ => false
    localeFormatPolicy := {date := fun _ _ => JSString.empty}
    mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
    power := fun _ _ => Number.zero }

/-- A chart miss never counts as a Syntax Error. -/
private def probe (words : List String) (accept : Bool) (moduleGoal := false) (args : List Argument := [.on .In]) : Bool :=
  let cfg : Config := {moduleGoal}
  match Chart.parse cfg .Expression args (words.map token) 200000 with
  | .error _ => false
  | .ok p =>
    selectsArrow (root p) &&
    match Chart.refineTree cfg (root p) 200000 with
    | .error _ => false
    | .ok result =>
      let tree := result.val
      let context := mode realm cfg
      match SourceCode.checkTree context {} tree,
          translateBody realm context {} tree,translateExpression realm {} cfg tree with
      | .ok (), .ok (.expr e), .ok _ =>
        accept && e.functionDefinition && e.isAnonymousFunctionDefinition && !e.hasName
      | .error .syntaxError, .error .syntaxError, .error .syntaxError => !accept
      | _,_,_ => false

#guard probe ["x","=>","x"] true
#guard probe ["(","x",",",")","=>","x"] true
#guard probe ["async","x","=>","await","x"] true
#guard probe ["async","(","x",")","=>","await","x"] true
#guard probe ["(","x","=","0",")","=>","\"use strict\""] true
#guard probe ["(","x","=","0",")","=>","{","\"use strict\"",";","}"] false
#guard probe ["async","(","x","=","0",")","=>","{","\"use strict\"",";","}"] false
#guard probe ["(","x",",","x",")","=>","0"] false
#guard probe ["async","(","x",",","x",")","=>","0"] false
#guard probe ["x","=>","{","let","x",";","}"] false
#guard probe ["async","x","=>","{","let","x",";","}"] false
#guard probe ["eval","=>","0"] true
#guard probe ["eval","=>","0"] false true
#guard probe ["async","(","eval",")","=>","{","\"use strict\"",";","}"] false


#guard probe ["(","x","=","yield","y",")","=>","0"] false false [.on .In,.on .Yield]
#guard probe ["(","x","=","await","y",")","=>","0"] false false [.on .In,.on .Await]
#guard probe ["(","x","=","async","y","=>","await","y",")","=>","x"] true
#guard probe ["async","(","x",")","=>","{","return","x",";","}"] true

/-- Negative examples must include a successful primary parse and
a proof that *every* possible refinement of that parse is blocked. -/
private structure Blocked (args : List Argument) (ts : Grammar.Stream) where
  parsed : Parse {} .AsyncArrowFunction args ts
  impossible : ∀ tree, ¬FullyRefines {} (root parsed) tree

private def blocked (words : List String) (wait : Bool) :
    Option (Blocked [.on .In,if wait then .on .Await else .on .Yield] (words.map token)) := do
  let .ok parsed := Chart.parse {} .AsyncArrowFunction
    [.on .In,if wait then .on .Await else .on .Yield] (words.map token) 200000 | none
  match eq : root parsed with
  | .production .AsyncArrowFunction _ _ [cover,_,_] =>
    if kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead then
      if bad : containsNonterminal cover (if wait then .AwaitExpression else .YieldExpression) then
        return ⟨parsed,fun _ => by
          rw [eq]
          apply async_suspension kind
          cases wait
          · exact .inl bad
          · exact .inr bad⟩
      else none
    else none
  | _ => none

#guard (blocked ["async","(","x","=","await","y",")","=>","0"] true).isSome
#guard (blocked ["async","(","x","=","yield","(","y",")",")","=>","0"] false).isSome

/-- The same tokens `await (y)` are an ordinary call in the original
~Await cover, then an AwaitExpression in the +Await supplemental head.
The current §15.9.1 check belongs to the first of these two parses. -/
private def changedHead (words : List String) : Bool := Id.run do
  let .ok parsed := Chart.parse {} .AsyncArrowFunction [.on .In] (words.map token) 200000 | return false
  let some cover := (root parsed).children.head? | return false
  let .ok refined := Chart.refineTree {} (root parsed) 200000 | return false
  let some head := refined.val.children.head? | return false
  return cover.symbol == some .CoverCallExpressionAndAsyncArrowHead &&
    validAsyncCover cover && head.symbol == some .AsyncArrowHead &&
    containsNonterminal head .AwaitExpression

#guard changedHead ["async","(","x","=","await","(","y",")",")","=>","0"]
#guard probe ["async","(","x","=","await","(","y",")",")","=>","0"] true
#guard (blocked ["async","(","x","=","await","(","y",")",")","=>","0"] true).isSome

/-- Conversely the +Yield cover sees a YieldExpression where a bare
supplemental reparse under ~Yield sees an ordinary call. -/
private def changedYield (words : List String) : Bool := Id.run do
  let some bad := blocked words false | return false
  let some cover := (root bad.parsed).children.head? | return false
  let .ok parsed := Chart.parse {} .AsyncArrowHead [] cover.span 200000 | return false
  let .ok head := Chart.refineTree {} (root parsed) 200000 | return false
  return containsNonterminal cover .YieldExpression && !containsNonterminal head.val .YieldExpression

#guard changedYield ["async","(","x","=","yield","(","y",")",")","=>","0"]
#guard probe ["async","(","x","=","async","y","=>","await","y",")","=>","x"]
    true false [.on .In,.on .Await]

end Checks.ArrowAudit
