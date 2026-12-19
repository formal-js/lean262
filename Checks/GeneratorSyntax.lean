import Checks.Generators
import Ecma262.Runtime.Script
import Ecma262.Runtime.GeneratorCreate
import Ecma262.Runtime.Yield

namespace Checks.GeneratorSyntax
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Checks.Generators (asyncTok fn star lp rp lb rb y)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def falsity : Token := {text := [102,97,108,115,101],leading := [32]}
def semi : Token := {text := [59]}
def dollar : Token := {text := [36]}
def eq : Token := {text := [61]}

def operand (ρ : Env) (rest : Grammar.Stream) :
    Derivation {} (productions {}) ρ
      [.call .AssignmentExpression [.pass .In,.on .Yield,.pass .Await]]
      (falsity :: rest) rest := by
  iterate 19
    refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],[.call .Literal []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := rest)
    (r := ⟨[],[.token .BooleanLiteral []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .token (t := falsity) ?_ .done
  exact Derivation.call (part := input falsity.text) (ts := [])
    (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := falsity.text) (ts := []) rfl .done) rfl .done

def valued : Parse {} .YieldExpression [] [y,falsity] := by
  exact Derivation.call (part := [y,falsity]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp)
    (.word (t := y) rfl (.noLT rfl (operand _ []))) rfl .done

def delegated : Parse {} .YieldExpression [] [y,star,falsity] := by
  exact Derivation.call (part := [y,star,falsity]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.word (t := y) rfl (.noLT rfl (.word (t := star) rfl (operand _ [])))) rfl .done

def statements := [y,falsity,semi]

/-- The same body is derived with +Yield and the actual Await argument
of the respective generator production. The final brace stays unconsumed. -/
def yieldingBody (ρ : Env) (mode : Argument) :
    Derivation {} (productions {}) ρ [.call .FunctionBody [.on .Yield,mode]]
      (statements ++ [rb]) [rb] := by
  iterate 2
    refine Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine .take ?_
  iterate 2
    refine Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := statements) (ts := [rb])
    (r := ⟨[],[.call .ExpressionStatement [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look rfl ?_) rfl .done
  refine Derivation.call (part := [y,falsity]) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := [y,falsity]) (ts := [semi,rb]) (r := ⟨[(.Yield,true)],_,.always⟩)
    (.tail _ (.head _)) ?_ ?_ rfl .done
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  exact Derivation.call (part := [y,falsity]) (ts := [semi,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp)
    (.word (t := y) rfl (.noLT rfl (operand _ [semi,rb]))) rfl .done

def tailTokens := [rp,lb,y,falsity,semi,rb]

abbrev Params (mode : Argument) (ts : Grammar.Stream) :=
  ∀ ρ {more : List Atom} {rest : Grammar.Stream},
    Derivation {} (productions {}) ρ more tailTokens rest →
    Derivation {} (productions {}) ρ (.call .FormalParameters [.on .Yield,mode] :: more)
      (ts ++ tailTokens) rest

def noParams (mode : Argument) : Params mode [] := by
  intro ρ more rest next
  exact Derivation.call (part := []) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl next

def syncTokens (ts : Grammar.Stream) := [fn,star,lp] ++ ts ++ tailTokens
def asyncTokens (ts : Grammar.Stream) := asyncTok :: syncTokens ts

def syncExpr (ts : Grammar.Stream) (params : Params (.off .Await) ts) :
    Parse {} .GeneratorExpression [] (syncTokens ts ++ []) := by
  refine Derivation.call (part := syncTokens ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  rw [List.append_nil]
  refine .word (t := fn) rfl (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))
  refine params _ (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def asyncExpr (ts : Grammar.Stream) (params : Params (.on .Await) ts) :
    Parse {} .AsyncGeneratorExpression [] (asyncTokens ts ++ []) := by
  refine Derivation.call (part := asyncTokens ts) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  rw [List.append_nil]
  refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl
    (.word (t := star) rfl (.skip (.word (t := lp) rfl ?_)))))
  refine params _ (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)


def dollarIdentifier (ρ : Env) :
    Derivation {} (productions {}) ρ [.call .IdentifierName []] (input dollar.text) [] := by
  iterate 2
    refine Derivation.call (part := input dollar.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input dollar.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [36]) (ts := []) rfl .done) rfl .done

def badTokens := [dollar,eq,y]

/-- A genuine parse of a forbidden default parameter. Yield is enabled
in these parameter lists. A separate early error removes this program. -/
def badParams (mode : Argument) : Params mode badTokens := by
  intro ρ more rest next
  refine Derivation.call (part := badTokens) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  iterate 4
    refine Derivation.call (part := badTokens) (ts := tailTokens) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [dollar]) (ts := eq :: y :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.take ?_)
  · exact Derivation.call (part := [dollar]) (ts := eq :: y :: tailTokens) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.token (t := dollar) (dollarIdentifier _) .done) rfl .done
  refine Derivation.call (part := [eq,y]) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := eq) rfl ?_) rfl .done
  refine Derivation.call (part := [y]) (ts := tailTokens) (r := ⟨[(.Yield,true)],_,.always⟩)
    (.tail _ (.head _)) ?_ ?_ rfl .done
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  exact Derivation.call (part := [y]) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := y) rfl .done) rfl .done

def syncTree := root (syncExpr [] (noParams _))
def asyncTree := root (asyncExpr [] (noParams _))
def badSync := root (syncExpr badTokens (badParams _))
def badAsync := root (asyncExpr badTokens (badParams _))

theorem valid_sync :
    validGenerator false syncTree = .ok true ∧
    validGenerators .script syncTree = .ok () := by exact ⟨rfl,rfl⟩

theorem valid_async :
    validGenerator false asyncTree = .ok true ∧
    validGenerators .script asyncTree = .ok () := by exact ⟨rfl,rfl⟩

theorem invalid_sync :
    validGenerator false badSync = .ok false ∧
    validGenerators .script badSync = .error .syntaxError := by exact ⟨rfl,rfl⟩

theorem invalid_async :
    validGenerator false badAsync = .ok false ∧
    validGenerators .script badAsync = .error .syntaxError := by exact ⟨rfl,rfl⟩

def params (tree : Node) (asyncMode : Bool) := tree.children[if asyncMode then 4 else 3]?.getD tree
def genBody (tree : Node) (asyncMode : Bool) := tree.children[if asyncMode then 7 else 6]?.getD tree

theorem wrapped_sync :
    (genBody syncTree false).symbol = some .GeneratorBody ∧
    (genBody syncTree false).children.map Node.symbol = [some .FunctionBody] ∧
    (genBody syncTree false).contains .YieldExpression = true := by exact ⟨rfl,rfl,rfl⟩

theorem wrapped_async :
    (genBody asyncTree true).symbol = some .AsyncGeneratorBody ∧
    (genBody asyncTree true).children.map Node.symbol = [some .FunctionBody] ∧
    (genBody asyncTree true).contains .YieldExpression = true := by exact ⟨rfl,rfl,rfl⟩

def falseOperand : Evaluation := .done (.value (.boolean false))

def falseLiteral : IR.Code := .literal (.boolean false)

/-- The literal evaluates to its value. -/
theorem false_literal (r : Realm) : falseLiteral.denote r = falseOperand := rfl

def yielding (arg : IR.Code) (delegate : Bool) : Syntax.Expr :=
  {code := .yield arg delegate}

theorem yielding_eval (r : Realm) (delegate : Bool) :
    (yielding falseLiteral delegate).eval r =
      (do return .value (← evaluateYield r (some falseOperand) delegate)) := rfl

theorem bare_yields_undefined (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root Generators.bare) = .ok (.expr {code := .yieldEmpty}) := by
  rfl

theorem bare_yield_eval (r : Realm) :
    (IR.Code.yieldEmpty : IR.Code).denote r = (do return .value (← yieldOp r .undefined)) := by
  rfl

theorem yield_value (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root valued) =
      .ok (.expr (yielding falseLiteral false)) := by rfl

theorem yield_delegate (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root delegated) =
      .ok (.expr (yielding falseLiteral true)) := by rfl

def expectedBody : ScriptBody := ScriptBody.list
  [{code := .expression (yielding falseLiteral false).code}]

theorem sync_body (r : Realm) :
    ScriptSyntax.translateBody r {} {} (genBody syncTree false) = .ok (.body expectedBody) := by
  rfl

theorem async_body (r : Realm) :
    ScriptSyntax.translateBody r {} {} (genBody asyncTree true) = .ok (.body expectedBody) := by
  rfl

def spec (tree : Node) (asynchronous : Bool) (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText tree.span,params tree asynchronous,genBody tree asynchronous,false,asynchronous,path,{}⟩

def expectedExpr (f : OrdinaryFunctionSyntax) : Syntax.Expr :=
  {code := .generator f none, functionDefinition := true}

theorem generator_expression (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} syncTree path =
      .ok (.expr (expectedExpr (spec syncTree false path))) := by rfl

theorem async_generator_expression (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} asyncTree path =
      .ok (.expr (expectedExpr (spec asyncTree true path))) := by rfl

theorem rejects_yield_in_sync_params (r : Realm) :
    ScriptSyntax.translateBody r {} {} badSync = .error .syntaxError := by rfl

theorem rejects_yield_in_async_params (r : Realm) :
    ScriptSyntax.translateBody r {} {} badAsync = .error .syntaxError := by rfl

theorem anonymous_default_declaration (r : Realm) (path : List Nat) :
    let t := root Generators.defaultAsync
    ScriptSyntax.translateBody r {} {} t path =
      .ok (.body {
        code := .empty,
        variables := [.function syntheticDefault (.generator (spec t true path) none)]}) := by
  rfl

def methodTokens := [star,dollar,lp] ++ tailTokens

def methodHead (ρ : Env) {more : List Atom} {rest : Grammar.Stream}
    (next : Derivation {} (productions {}) ρ more (lp :: tailTokens) rest) :
    Derivation {} (productions {}) ρ
      (.call .ClassElementName [.pass .Yield,.pass .Await] :: more)
      (dollar :: lp :: tailTokens) rest := by
  refine Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := dollar) (dollarIdentifier _) .done) rfl .done

def syncMethod : Parse {} .GeneratorMethod [] methodTokens := by
  refine Derivation.call (part := methodTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := star) rfl (methodHead _ (.word (t := lp) rfl ?_))) rfl .done
  refine Derivation.call (part := []) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  · exact Derivation.call (part := []) (ts := tailTokens) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def asyncMethod : Parse {} .AsyncGeneratorMethod [] (asyncTok :: methodTokens) := by
  refine Derivation.call (part := asyncTok :: methodTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := asyncTok) rfl (.noLT rfl
      (.word (t := star) rfl (methodHead _ (.word (t := lp) rfl ?_))))) rfl .done
  refine Derivation.call (part := []) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  · exact Derivation.call (part := []) (ts := tailTokens) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def methodName : IR.MethodKey := .property (.text ⟨[36],by decide⟩)

theorem sync_method (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} (root syncMethod) path =
      .ok (.member (.generatorMethod (spec (root syncMethod) false path) methodName)) := by rfl

theorem async_method (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} (root asyncMethod) path =
      .ok (.member (.generatorMethod (spec (root asyncMethod) true path) methodName)) := by rfl

def iteratorField (c : Cell) (k : Key) (v : Value) : Cell :=
  {c with base := c.base.put k ⟨.data v true,true,true⟩}

/-- Execute the translated body up to suspension. A fresh iterator result
carries false in both its value and done properties. A resumed expression
statement then propagates either a value or an abrupt completion. -/
theorem sync_suspends (r : Realm) (h : Heap) (obj : ObjectId)
    (kind : h.generatorKind = some false) (fresh : h.objects obj = none) :
    let initial : Cell := {base := Ordinary.create (some r.objectProto)}
    let valued := iteratorField initial (key "value") (.boolean false)
    let final := iteratorField valued (key "done") (.boolean false)
    let out := ((h.set obj initial).set obj valued).set obj final
    ∃ code resume, ScriptSyntax.translateBody r {} {} (genBody syncTree false) = .ok (.body code) ∧
      Suspends (objectDispatch r) h (code.run r) out (.yielding (.object obj)) resume ∧
      (∀ v, resume (.ok v) = .done (.normal (some v))) ∧
      (∀ e, resume (.error e) = .fail e) := by
  intro initial valued final out
  refine ⟨expectedBody,?_,sync_body r,?_,?_,?_⟩
  rotate_left
  · refine .step .generatorKind ?_
    simp only [Program.bind,kind]
    refine .step (.alloc fresh) ?_
    have f := h.get_set obj initial
    have fv := (h.set obj initial).get_set obj valued
    refine .step (response := .ok true) (.invoke f (body := do write obj valued; return true)
      ?_ (.step (.write f) .done)) ?_
    · rfl
    refine .step (response := .ok true) (.invoke fv (body := do write obj final; return true)
      ?_ (.step (.write fv) .done)) ?_
    · rfl
    exact .yielded
  · intro v; rfl
  · intro e; rfl

theorem async_await_first (r : Realm) :
    ∃ code k, ScriptSyntax.translateBody r {} {} (genBody asyncTree true) =
        .ok (.body (ScriptBody.list [{code := .expression code}])) ∧
      code.denote r = Program.step .generatorKind k ∧
      k (.ok (some true)) =
        (do return Operand.value (← asyncGeneratorYield r (← await r (.boolean false)))) := by
  refine ⟨(yielding falseLiteral false).code,?_,async_body r,?_,?_⟩
  rotate_left
  · rfl
  exact Program.bind_assoc (await r (.boolean false)) (asyncGeneratorYield r)
    (fun v => .done (Operand.value v))

def declarationTokens := fn :: methodTokens

def declarationName (ρ : Env) {more : List Atom} {rest : Grammar.Stream}
    (next : Derivation {} (productions {}) ρ more (lp :: tailTokens) rest) :
    Derivation {} (productions {}) ρ
      (.call .BindingIdentifier [.pass .Yield,.pass .Await] :: more)
      (dollar :: lp :: tailTokens) rest := by
  refine Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact Derivation.call (part := [dollar]) (ts := lp :: tailTokens) (r := ⟨[],_,_⟩)
    (.head _) (by simp) (.token (t := dollar) (dollarIdentifier _) .done) rfl .done

def syncDeclaration : Parse {} .GeneratorDeclaration [] declarationTokens := by
  refine Derivation.call (part := declarationTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := fn) rfl (.word (t := star) rfl
      (declarationName _ (.word (t := lp) rfl ?_)))) rfl .done
  refine noParams _ _ (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def asyncDeclaration : Parse {} .AsyncGeneratorDeclaration [] (asyncTok :: declarationTokens) := by
  refine Derivation.call (part := asyncTok :: declarationTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl
      (.word (t := star) rfl (declarationName _ (.word (t := lp) rfl ?_)))))) rfl .done
  refine noParams _ _ (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  exact Derivation.call (part := statements) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (yieldingBody _ _) rfl (.word (t := rb) rfl .done)

def dollarName : JSString := ⟨[36],by decide⟩

def declarationCode (tree : Node) (asyncMode : Bool) (path : List Nat) : ScriptBody :=
  let p := tree.children[if asyncMode then 5 else 4]?.getD tree
  let b := tree.children[if asyncMode then 8 else 7]?.getD tree
  let f : OrdinaryFunctionSyntax := ⟨sourceText tree.span,p,b,false,asyncMode,path,{}⟩
  {code := .empty,variables := [.function dollarName (.generator f (some dollarName))]}

theorem sync_declaration (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} (root syncDeclaration) path =
      .ok (.body (declarationCode (root syncDeclaration) false path)) := by rfl

theorem async_declaration (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} (root asyncDeclaration) path =
      .ok (.body (declarationCode (root asyncDeclaration) true path)) := by rfl

end Checks.GeneratorSyntax
