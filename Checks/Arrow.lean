import Ecma262.Runtime.FunctionExecution

namespace Checks.Arrow
open Ecma262 Ecma262.Grammar Ecma262.Runtime
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def arrow : Token := ⟨[61,62],false,[32]⟩
def lb : Token := ⟨[123],false,[32]⟩
def rb : Token := ⟨[125],false,[]⟩
def params := [lp,rp]
def src := [lp,rp,arrow,lb,rb]

def actual : Parse {} .ArrowFunction [.on .In] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := params) (ts := [arrow,lb,rb])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := params) (ts := [arrow,lb,rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [lb,rb]) (ts := [])
      (r := ⟨[],[.word [123],.call .FunctionBody [.off .Yield,.off .Await],.word [125]],.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := lb) rfl ?_) rfl .done
    refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
    refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.skip .done) rfl .done

def supplemental (env : Env) : Parse {} .ArrowFormalParameters (arrowArgs env) params := by
  refine Derivation.call (part := params) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

def refinedTree : Node :=
  match root actual with
  | .production nt ts env [.production a ps ρ _,tok,body] =>
    .production nt ts env [.production a ps ρ [root (supplemental ρ)],tok,body]
  | tree => tree

theorem valid : Refines {} (root actual) refinedTree := by
  refine .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
  exact .arrow _ rfl (supplemental _) .unchanged

theorem requires_refinement (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root actual) =
      .error (.unsupported (some .ArrowFormalParameters)) := by rfl

theorem exact_source : sourceText refinedTree.span = [40,41,32,61,62,32,123,125] := by rfl

theorem anonymous (r : Realm) :
    ∃ e, ScriptSyntax.translateBody r {} {} refinedTree = .ok (.expr e) ∧
      e.isAnonymousFunctionDefinition = true ∧ e.hasName = false := by
  let params := refinedTree.children[0]?.getD refinedTree
  let body := refinedTree.children[2]?.getD refinedTree
  exact ⟨ScriptSyntax.arrowExpression ⟨sourceText src,params,body,false,false,[],{}⟩,rfl,rfl,rfl⟩

def strictSlots (scope : EnvId) : FunctionSlots :=
  {sourceText := sourceText src,params := refinedTree.children[0]?.getD refinedTree,
   code := refinedTree.children[2]?.getD refinedTree,strict := true,thisMode := .lexical,
   scope,privateEnv := none,origin := none}

theorem compiles (r : Realm) (scope : EnvId) :
    compileFunction r (strictSlots scope) {} =
      .ok ⟨[],{run := emptyStatement}⟩ := by rfl

/-- A strict enclosing scope, arbitrary receiver, and arbitrary actuals.
The call allocates its function environment and a list iterator, leaves
the iterator suspended without observing any arguments, and restores the caller. -/
theorem call (caller r : Realm) (scope eid : EnvId) (fn : ObjectId)
    (h : Heap) (c : Cell) (found : h.objects fn = some c)
    (kind : c.flavor = .function (strictSlots scope)) (realm : c.realm = some r)
    (fresh : h.envs eid = none) (g : ObjectId) (freshObject : h.objects g = none)
    (freshState : h.generators g = none) (recv : Value) (args : List Value) :
    let env := Environment.function (.create fn true scope none)
    let h₁ := {h with envs := fun i => if i = eid then some env else h.envs i, envsBounded := h.envsBounded.update eid env}
    let it : Cell := {base := Ordinary.create (some r.iteratorProto),generatorSlots := some {asynchronous := false}}
    let frame : GeneratorFrame := ⟨{realm := r,generator := some g},fun _ => listIteratorBody r args⟩
    let h₂ := (h₁.set g it).storeFrame g (some frame)
    Runs (ecmaDispatch caller) h (invoke fn (.call recv args)) h₂ (.ok .undefined) := by
  intro env h₁ it frame h₂
  let ctx : ExecutionContext :=
    {realm := r,function := some fn,lexical := some eid,variableEnv := some eid}
  let start := {h₂ with contexts := ctx :: h.contexts}
  let code : FunctionCode := ⟨[],{run := emptyStatement}⟩
  refine .step (.invoke found (body := ordinaryCall r fn (strictSlots scope) code recv args) ?_ ?_) .done
  · simp [ecmaDispatch,kind,functionBody,realm,compiles,Except.toOption,code]
  · refine .step (.newEnv fresh) ?_
    refine withContext_restores _ h₁ start ctx _ _ ?_
    apply Runs.expose_normal
    refine .step .contexts (.step .resolve (.step .resolve ?_))
    refine .step (.alloc freshObject) (.step .contexts (.step .resolve ?_))
    refine .step .contexts (.step .replaceContexts ?_)
    refine .step .contexts (.step .replaceContexts (.saveGenerator freshState ?_))
    refine .step .replaceContexts ?_
    refine .step .contexts (.step .replaceTop ?_)
    refine .step .contexts (.step .resolve (.step .resolve ?_))
    have live : start.envs eid = some env := by simp [start,h₂,Heap.storeFrame,Heap.set,h₁]
    exact .step (.readEnv live) (.step .resolve .done)

end Checks.Arrow
