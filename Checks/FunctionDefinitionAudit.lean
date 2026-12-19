import Ecma262.Runtime.FunctionDefinitionAudit
import Checks.ParameterAudit

namespace Checks.FunctionDefinitionAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ScriptSyntax
open Ecma262.Runtime.FunctionDefinitionAudit
open Checks.Declarations (fn lp rp lb rb yieldTok defTokens y)
open Checks.ClassSyntax (binding bindingC className eqToken)
open Checks.ParameterAudit (asyncT tokens firstDefault paramC)
open Checks.ParameterErrors (x comma appendParam bindingX)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def asyncFn := {fn with leading := [32]}
def signature := lp :: (tokens ++ [rp,lb,rb])
def namedTokens := fn :: binding :: signature
def asyncTokens := asyncT :: asyncFn :: binding :: signature

local macro "withDefaults" : tactic =>
  `(tactic| (
    refine bindingC (rest := signature) (.word (t := lp) rfl ?_)
    refine Derivation.call (part := tokens) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp)
      (appendParam firstDefault paramC (rest := [rp,lb,rb]) .done) rfl (.word rfl (.word rfl ?_))
    refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word rfl .done)
  ))

def ordinary : Parse {} .FunctionDeclaration [] namedTokens := by
  firstRule namedTokens
  refine .word (t := fn) rfl ?_
  withDefaults
  prefixRule [] leaving [rb]
  exact .skip .done

def asynchronous : Parse {} .AsyncFunctionExpression [] asyncTokens := by
  firstRule asyncTokens
  refine .word (t := asyncT) rfl (.noLT rfl (.word (t := asyncFn) rfl (.take ?_)))
  withDefaults
  iterate 2 prefixRule [] leaving [rb]
  exact .skip .done

def anonymousTokens := [fn,lp,rp,lb,rb]
def anonymous : Parse {} .FunctionExpression [] anonymousTokens := by
  firstRule anonymousTokens
  refine .word (t := fn) rfl (.skip (.word (t := lp) rfl ?_))
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb]
  exact .skip .done

def defaultTokens := [asyncT,asyncFn,lp,rp,lb,rb]
def exported : Parse {} .AsyncFunctionDeclaration [.on .Default] defaultTokens := by
  refine Derivation.call (part := defaultTokens) (ts := []) (r := ⟨[(.Default,true)],_,.always⟩)
    (.tail _ (.head _)) (by simp; rfl) ?_ rfl .done
  refine .word (t := asyncT) rfl (.noLT rfl (.word (t := asyncFn) rfl (.word (t := lp) rfl ?_)))
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 2 prefixRule [] leaving [rb]
  exact .skip .done

def strictName : Parse {} .FunctionExpression [] defTokens := by
  firstRule defTokens
  refine .word (t := fn) rfl (.take ?_)
  refine Derivation.call (part := [yieldTok]) (ts := [lp,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl .done) rfl (.word rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb]
  exact .skip .done

def ordinaryTree (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText namedTokens,(root ordinary).children[3],(root ordinary).children[6],false,false,path,{}⟩

def asyncTree (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText asyncTokens,(root asynchronous).children[4],(root asynchronous).children[7],
    false,true,path,{}⟩

def anonymousTree : OrdinaryFunctionSyntax :=
  ⟨sourceText anonymousTokens,(root anonymous).children[2],(root anonymous).children[5],false,false,[],{}⟩

def defaultTree : OrdinaryFunctionSyntax :=
  ⟨sourceText defaultTokens,(root exported).children[3],(root exported).children[6],
    true,true,[],{moduleGoal := true}⟩

variable (r : Realm) (path : List Nat)

theorem four_goals :
    Form .declaration (root ordinary) ∧ Form .expression (root anonymous) ∧
    Form .asyncDeclaration (root exported) ∧ Form .asyncExpression (root asynchronous) :=
  ⟨generated .declaration ordinary,generated .expression anonymous,generated .asyncDeclaration exported,
    generated .asyncExpression asynchronous⟩

theorem named_declaration :
    boundNames (root ordinary) = .ok [className] ∧
    SourceCode.checkFunction {} (root ordinary) = .ok () ∧
    translateBody r {} {} (root ordinary) path =
      .ok (.body (declare (ordinaryTree path) (some className) false)) ∧
    expectedArgumentCount (ordinaryTree path).params = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem named_expression :
    SourceCode.checkFunction {} (root asynchronous) = .ok () ∧
    translateBody r {} {} (root asynchronous) path =
      .ok (.expr (functionExpression (asyncTree path) (some className))) ∧
    expectedArgumentCount (asyncTree path).params = 0 := ⟨rfl,rfl,rfl⟩

theorem default_name :
    boundNames (root exported) = .ok [syntheticDefault] ∧
    translateBody r {strict := true,moduleGoal := true} {} (root exported) =
      .ok (.body (declare defaultTree none false)) ∧
    functionsToInitialize ((declare defaultTree none false).variables.map IR.VarDecl.denote) =
      [(syntheticDefault,instantiateOrdinaryFunctionDeclaration defaultTree (.inl (.str moduleDefault)))] :=
  ⟨rfl,rfl,rfl⟩

theorem strict_name :
    SourceCode.checkFunction {strict := true} (root strictName) = .error .syntaxError ∧
    translateBody r {strict := true} {} (root strictName) = .error .syntaxError ∧
    SourceCode.checkFunction {} (root strictName) = .ok () := ⟨rfl,rfl,rfl⟩

def awaitT : Token := {text := [97,119,97,105,116]}
def spaced := {Checks.PatternAudit.thisT with leading := [32]}
def badArg := [x,eqToken,awaitT,spaced]
def badAsync := asyncT :: asyncFn :: lp :: (badArg ++ [rp,lb,rb])

/-- The parameter grammar admits this cover. The definition rejects
the AwaitExpression supplied by the equivalent supplemental production. -/
def awaiting : Parse {} .AsyncFunctionExpression [] badAsync := by
  firstRule badAsync
  refine .word (t := asyncT) rfl (.noLT rfl (.word (t := asyncFn) rfl (.skip (.word (t := lp) rfl ?_))))
  refine Derivation.call (part := badArg) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · iterate 4 prefixRule badArg leaving [rp,lb,rb]
    refine bindingX (rest := [eqToken,awaitT,spaced,rp,lb,rb]) (.take ?_)
    prefixRule [eqToken,awaitT,spaced] leaving [rp,lb,rb]
    refine .word (t := eqToken) rfl ?_
    iterate 14 prefixRule [awaitT,spaced] leaving [rp,lb,rb]
    refine Derivation.call (part := [awaitT,spaced]) (ts := [rp,lb,rb])
      (r := ⟨[(.Await,true)],_,.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp; rfl) ?_ rfl .done
    prefixRule [awaitT,spaced] leaving [rp,lb,rb]
    refine .word (t := awaitT) rfl ?_
    iterate 6 prefixRule [spaced] leaving [rp,lb,rb]
    exact .word (t := spaced) rfl .done
  · refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word rfl .done)
    iterate 2 prefixRule [] leaving [rb]
    exact .skip .done

theorem await_error :
    runtimeCoversReady (root awaiting) = true ∧
    SourceCode.checkFunction {} (normalizeEquivalentCovers (root awaiting)) = .error .syntaxError ∧
    translateBody r {} {} (root awaiting) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

variable {h : Heap} {ctx : ExecutionContext} {outer env : EnvId} {obj p : ObjectId}

theorem default_async (top : h.contexts.head? = some ctx) (fresh : h.objects obj = none)
    (priv : Option PrivateEnv) :
    let after := installed h ctx defaultTree env priv obj moduleDefault
    Runs (ecmaDispatch r) h (factory defaultTree none env priv) after (.ok obj) ∧
    ∃ c, after.objects obj = some c ∧ c.constructor = false ∧
      c.base.own (key "prototype") = none ∧
      c.base.own (key "name") = some ⟨.data (.string moduleDefault) false,false,true⟩ := by
  intro after
  have made : Built h ctx defaultTree (.inl (.str moduleDefault)) env priv obj after :=
    .async rfl fresh
  obtain ⟨cell,visible⟩ := made.string
  exact ⟨(declaration_iff top defaultTree _ _ _).mpr ⟨obj,made,rfl⟩,
    cell,visible.found,visible.constructorFlag,visible.async rfl,visible.functionName⟩

theorem inferred_constructor (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some outer)
    (fresh : h.objects obj = none) (available : h.objects p = none) (ne : obj ≠ p) (s : JSString) :
    ∃ x after, translateBody r {} {} (root anonymous) = .ok (.expr x) ∧
      Runs (ecmaDispatch r) h (AssignmentRhs.evaluate r (some s) (x.rhs r)) after (.ok (.object obj)) ∧
      after.objects p = some (prototype ctx.realm obj) ∧
      ∃ c, after.objects obj = some c ∧ c.constructor = true ∧
        c.base.own (key "name") = some ⟨.data (.string s) false,false,true⟩ := by
  have proof := Built.ordinary (ctx := ctx) (t := anonymousTree) (env := outer)
    (priv := ctx.privateEnv) (s := s) rfl fresh available ne
  obtain ⟨cell,visible⟩ := proof.string
  exact ⟨functionExpression anonymousTree none,_,rfl,
    (inferred top lex r s).mpr ⟨obj,proof,rfl⟩,(constructor_pair ne).2.1,
    cell,visible.found,visible.constructorFlag,visible.functionName⟩

theorem self_reference (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some outer)
    (free : h.envs env = none) (fresh : h.objects obj = none) :
    ∃ x after, translateBody r {} {} (root asynchronous) path = .ok (.expr x) ∧
      Runs (ecmaDispatch r) h (x.eval r) after (.ok (.value (.object obj))) ∧
      after.envs env = some (.declarative (filled outer className obj)) ∧
      (∀ i, i ≠ env → after.envs i = h.envs i) ∧
      ∃ c, Properties h ctx (asyncTree path) env ctx.privateEnv obj className after c := by
  let start := localScope h outer env className
  let after := installed start ctx (asyncTree path) env ctx.privateEnv obj className
  have made : Built start ctx (asyncTree path) (.inl (.str className)) env ctx.privateEnv obj after :=
    .async rfl fresh
  have self : Recursive h ctx (asyncTree path) outer className obj
      (EnvironmentRecords.store after env (.declarative (filled outer className obj))) :=
    ⟨env,after,free,made,rfl⟩
  obtain ⟨cell,visible⟩ := made.string
  refine ⟨_,_,(named_expression r path).2.1,
    (evaluation top lex (asyncTree path) (some className)).mpr ⟨obj,self,rfl⟩,
    EnvironmentRecords.at_store,?_,cell,?_⟩
  · intro i ne
    rw [EnvironmentRecords.elsewhere ne,made.envs]
    exact EnvironmentRecords.elsewhere ne
  · exact ⟨visible.found,visible.captured,visible.realm,visible.inherits,visible.callable,
      visible.constructorFlag,visible.length,visible.functionName,visible.ordinary,visible.async⟩

end Checks.FunctionDefinitionAudit
