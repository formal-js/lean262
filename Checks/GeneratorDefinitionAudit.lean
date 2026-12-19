import Ecma262.Runtime.GeneratorDefinitionAudit
import Ecma262.Runtime.LabelAudit.Long
import Checks.GeneratorSyntax

namespace Checks.GeneratorDefinitionAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.GeneratorDefinitionAudit
open Checks.Generators (asyncTok fn star lp rp lb rb defaultAsync anonymous)
open ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Oversized
open LabelAudit LabelAudit.Long Grammar.JSONScript.Build

def inputTokens (n : Nat) : Grammar.Stream := [fn,star,lp,rp,lb] ++ tokens n ++ [rb]

/-- An actual generator expression containing a labelled empty statement.
The final right brace remains in the input for every nested derivation. -/
def parsedGenerator (n : Nat) (large : 10 < n+1) :
    Parse {} .GeneratorExpression [] (inputTokens n) := by
  refine Derivation.call (part := inputTokens n) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp)
    (.word (t := fn) rfl (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))) rfl .done
  refine Derivation.call (part := []) (ts := [rp,lb] ++ tokens n ++ [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  refine Derivation.call (part := tokens n) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  iterate 2
    refine Derivation.call (part := tokens n) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine .take ?_
  iterate 2
    refine Derivation.call (part := tokens n) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens n) (ts := [rb])
    (r := ⟨[],[.call .LabelledStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by iterate 10 apply List.Mem.tail
        exact .head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens n) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [name n]) (ts := [colon,endMark,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · refine Derivation.call (part := [name n]) (ts := [colon,endMark,rb])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
      (.token (Grammar.JSONScript.Build.lexical ((build n).parse []) _) .done) ?_ .done
    have ok := (IdentifierReference.not_reserved ((name n).text.map Fin.val)
      (by simpa [name,letters,suffix])).1
    simp [Condition.holds,spelling,ok]
  · refine Derivation.call (part := [endMark]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [endMark]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    exact Derivation.call (part := [endMark]) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl .done) rfl .done

def fnEnv := bindArgs {} env [.on .Yield,.off .Await]
def fnList := bindArgs {} fnEnv [.pass .Yield,.pass .Await]
def listEnv := bindArgs {} fnList [.pass .Yield,.pass .Await,.on .Return]
def inside := pass (pass (pass listEnv))
def target (n : Nat) (nodes : List Node) := Node.production .LabelIdentifier [name n]
  (bindArgs {} inside [.pass .Yield,.pass .Await]) [
    .production .Identifier [name n] env [.token .IdentifierName (name n) nodes]]
def labelled (n : Nat) (idNode : Node) := Node.production .LabelledStatement (tokens n) inside [
  idNode,.terminal [colon],.production .LabelledItem [endMark] (pass inside) [
    .production .Statement [endMark] (pass (pass inside)) [
      .production .EmptyStatement [endMark] env [.terminal [endMark]]]]]
def body (n : Nat) (idNode : Node) := Node.production .GeneratorBody (tokens n) env [
  .production .FunctionBody (tokens n) fnEnv [
    .production .FunctionStatementList (tokens n) fnList [
      .production .StatementList (tokens n) listEnv [
        .production .StatementListItem (tokens n) (pass listEnv) [
          .production .Statement (tokens n) (pass (pass listEnv)) [labelled n idNode]]]]]]
def params := Node.production .FormalParameters [] fnEnv []
def wrapExpr (n : Nat) (nodes : List Node) := Node.production .GeneratorExpression (inputTokens n) env
  [.terminal [fn],.terminal [star],.terminal [lp],params,.terminal [rp],.terminal [lb],
    body n (target n nodes),.terminal [rb]]
def idNode (n : Nat) := target n [root ((build n).parse [])]
def gen (n : Nat) := wrapExpr n [root ((build n).parse [])]
def parts (n : Nat) : Parts := ⟨none,params,body n (idNode n)⟩

theorem root_eq (n : Nat) (large : 10 < n+1) :
    root (parsedGenerator n large) = gen n := by
  change wrapExpr n (lexical ((build n).parse []) env).forest = _
  rw [lexical_forest]
  rfl

theorem shape (n : Nat) : Layout ⟨false,false⟩ (gen n) (parts n) :=
  .unnamed rfl rfl rfl (by simp)

theorem badLabels (n : Nat) (large : 2^53 ≤ n+1) :
    validLabels (body n (idNode n)) = false ∧
    StatementErrors.oversizedLabel (body n (idNode n)) = true := by
  have missing : identifierStringValue (idNode n) = none := overflow n large
  have dup : containsDuplicateLabels (body n (idNode n)) [] = true := by
    let one := fun x : Bool => x || false
    change one (one (one (one (one (one (Grammar.Labels.inspect .duplicates
        (labelled n (idNode n)) {})))))) = true
    have fail : Grammar.Labels.inspect .duplicates (labelled n (idNode n)) {} = true := by
      have bad : route .duplicates {} (labelled n (idNode n)) = .stop true := by
        unfold idNode target at missing ⊢
        simp [route,labelled,Node.children,Node.symbol,Grammar.Labels.badLabel,missing]
      exact (inspect_iff .duplicates {} _).mpr ⟨[],.here bad⟩
    rw [fail]
    rfl
  have big : StatementErrors.oversizedLabel (idNode n) = true := by
    change ((identifierCodePoints (idNode n)).isSome &&
      (identifierStringValue (idNode n)).isNone) = true
    have read : identifierCodePoints (idNode n) = some (letters n) := decoded n
    rw [read,missing]
    rfl
  refine ⟨by simp [validLabels,dup],?_⟩
  let one := fun x : Bool => x || false
  change one (one (one (one (one (one (one (StatementErrors.oversizedLabel (idNode n)))))))) = true
  rw [big]
  rfl

theorem limit (n : Nat) (large : 2^53 ≤ n+1) (strict : Bool) :
    validGenerator strict (gen n) = .error .stringLimit := by
  have first : ((parts n).generator ⟨false,false⟩).valid strict = .ok true := by
    cases strict <;> rfl
  unfold validGenerator
  rw [(shape n).extract]
  change (do
    unless ← ((parts n).generator ⟨false,false⟩).valid strict do return false
    ((parts n).generator ⟨false,false⟩).validBody : ModuleResult Bool) = _
  rw [first]
  change (if validLabels (body n (idNode n)) then (pure true : ModuleResult Bool)
    else if StatementErrors.oversizedLabel (body n (idNode n))
    then do throw .stringLimit; return false else pure false) = _
  rw [(badLabels n large).1,(badLabels n large).2]
  rfl

theorem compiled_limit (n : Nat) (large : 2^53 ≤ n+1) (r : Realm)
    (opts : Options) (cfg : Config) (path : List Nat) :
    let d := parsedGenerator n (by omega)
    ((letters n).flatMap UTF16.encode).length = n+1 ∧
    fullyRefined (root d) = true ∧ validGenerator cfg.strict (root d) = .error .stringLimit ∧
    translateBody r cfg opts (root d) path = .error .stringLimit := by
  dsimp only
  rw [root_eq]
  have complete : fullyRefined (gen n) = true := by
    let one := fun x : Bool => true && (x && true)
    have bodyOk : fullyRefined (body n (idNode n)) = true := by
      change one (fullyRefined (tree n)) = true
      rw [Long.ready]
      rfl
    change one (fullyRefined (body n (idNode n))) = true
    rw [bodyOk]
    rfl
  refine ⟨width n,complete,limit n large cfg.strict,?_⟩
  unfold translateBody; rw [runtimeCoversReady_eq]
  rw [Supplemental.normalize_complete complete,complete]
  exact (shape n).reject (tail := Tail.functionRoot cfg.strict (gen n)) (by rw [limit n large]; rfl)

end Oversized

open Checks.GeneratorSyntax

variable {r : Realm} {h final : Heap} {ctx : ExecutionContext} {outer : EnvId}
    {host : Host} {policy : Option Sort.Policy}

theorem expression_runs (a : Bool) (path : List Nat)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer) :
    let node := if a then asyncTree else syncTree
    (∃ e, translateBody r {} {} node path = .ok (.expr e) ∧
      Runs (ecmaDispatch r {} host policy) h (e.eval r) final out) ↔
      ∃ fn, Created h ctx (spec node a path) outer ctx.privateEnv
        (.inl (.str JSString.empty)) final fn ∧ out = .ok (.value (.object fn)) := by
  cases a
  · simp only [Bool.false_eq_true,ite_false,generator_expression,Except.ok.injEq,Piece.expr.injEq,
      exists_eq_left']
    exact expression_iff top lexical _ none
  · simp only [ite_true,async_generator_expression,Except.ok.injEq,Piece.expr.injEq,exists_eq_left']
    exact expression_iff top lexical _ none

theorem default_export (path : List Nat) (scope : EnvId) (priv : Option PrivateEnv)
    (top : h.contexts.head? = some ctx) :
    let node := root defaultAsync
    let syntaxTree := spec node true path
    (∃ body factory, translateBody r {} {} node path = .ok (.body body) ∧
      body.code = .empty ∧ body.lexical = [] ∧ body.variables = [.function syntheticDefault factory] ∧
      Runs (ecmaDispatch r {} host policy) h (factory.instantiate scope priv) final out) ↔
      ∃ fn, Created h ctx syntaxTree scope priv (.inl (.str (lit "default"))) final fn ∧
        out = .ok fn := by
  let node := root defaultAsync
  have translated : translateBody r {} {} node path = .ok (.body (declaration (spec node true path) none)) := rfl
  change (∃ body factory, translateBody r {} {} node path = _ ∧ _) ↔ _
  simp only [translated,Except.ok.injEq,Piece.body.injEq]
  constructor
  · rintro ⟨_,_,rfl,_,_,decl,ran⟩
    cases decl
    exact (declaration_iff top _ _ _ none).mp ran
  · intro made
    exact ⟨_,_,rfl,rfl,rfl,rfl,(declaration_iff top _ _ _ none).mpr made⟩

theorem bad_initializer (a : Bool) (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    let node := if a then badAsync else badSync
    validGenerator cfg.strict node = .ok false ∧
      translateBody r cfg opts node path = .error .syntaxError := by
  cases a <;> cases cfg with
  | mk _ _ strict _ _ _ =>
    cases strict <;> exact ⟨rfl,rfl⟩

/-- function* $() { yield false; } as an expression. The binding uses
+Yield even in a non-generator source context. -/
def recursive : Parse {} .GeneratorExpression [] declarationTokens := by
  refine Derivation.call (part := declarationTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := fn) rfl (.word (t := star) rfl (.take ?_))) rfl .done
  refine Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := lp) rfl ?_)
  · exact Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.token (t := dollar) (dollarIdentifier _) .done) rfl .done
  refine noParams _ _ (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def recursiveSyntax (path : List Nat) : OrdinaryFunctionSyntax :=
  let tree := root recursive
  ⟨sourceText tree.span,tree.children[4]?.getD tree,tree.children[7]?.getD tree,false,false,path,{}⟩

theorem recursive_run (r : Realm) (host : Host) (policy : Option Sort.Policy) (path : List Nat)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer)
    (scope : EnvId) (fn proto : ObjectId)
    (free : h.envs scope = none) (fresh : h.objects fn = none)
    (vacant : h.objects proto = none) (different : proto ≠ fn) :
    ∃ expr final, translateBody r {} {} (root recursive) path = .ok (.expr expr) ∧
      expr.named r = none ∧
      Runs (ecmaDispatch r {} host policy) h (expr.eval r) final (.ok (.value (.object fn))) ∧
      final.envs scope = some (.declarative (ready outer dollarName fn)) ∧
      ∀ strict, Runs (ecmaDispatch r {} host policy) final
        (getBindingValue scope dollarName strict) final (.ok (.object fn)) := by
  let t := recursiveSyntax path
  let allocated := preallocated h outer scope dollarName
  let built := completedHeap allocated ctx t scope ctx.privateEnv fn proto dollarName
  let last := EnvironmentRecords.store built scope (.declarative (ready outer dollarName fn))
  have made : Named h ctx t outer dollarName last fn :=
    ⟨scope,built,free,⟨proto,dollarName,fresh,vacant,different,rfl,rfl⟩,rfl⟩
  refine ⟨expression t (some dollarName),last,rfl,rfl,
    (expression_iff top lexical t (some dollarName)).mpr ⟨fn,made,rfl⟩,EnvironmentRecords.at_store,?_⟩
  intro strict
  have bound : (ready outer dollarName fn).bindings dollarName =
      some ⟨.immutableBinding false,some (.object fn)⟩ := by simp [ready,Declarative.put]
  exact EnvironmentRecords.read_value_iff.mpr
    (.direct EnvironmentRecords.at_store rfl bound)

end Checks.GeneratorDefinitionAudit
