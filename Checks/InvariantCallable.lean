import Ecma262.Runtime.InvariantAudit.Callable
import Ecma262.Runtime.FunctionLaws
import Checks.Arrow
import Checks.ArgumentAudit

namespace Checks.InvariantCallable
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.Invariants
open Runtime.InvariantAudit
open Checks.Arrow (lp rp arrow params supplemental)
open Checks.CallAudit (nullT)
open Checks.ArgumentAudit (nullRhs)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- A generated grammar witness for a pure, concise arrow body. -/
def src := [lp,rp,arrow,nullT]
def actual : Parse {} .ArrowFunction [.on .In] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := params) (ts := [arrow,nullT])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.noLT rfl (.word (t := arrow) rfl ?_))
  · refine Derivation.call (part := params) (ts := [arrow,nullT]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)
  · refine Derivation.call (part := [nullT]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    refine Derivation.call (part := [nullT]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact nullRhs (rest := []) .done

def tree : Node :=
  match root actual with
  | .production nt ts env [.production a ps ρ _,tok,body] =>
    .production nt ts env [.production a ps ρ [root (supplemental ρ)],tok,body]
  | t => t

theorem valid : Refines {} (root actual) tree := by
  refine .production (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))
  exact .arrow _ rfl (supplemental _) .unchanged

def slots (scope : EnvId) : FunctionSlots :=
  {sourceText := sourceText src,params := tree.children[0]?.getD tree,
   code := tree.children[2]?.getD tree,strict := true,thisMode := .lexical,
   scope,privateEnv := none,origin := none}

def code : FunctionCode := ⟨[],{run := .done (.returnValue .null)}⟩

theorem compiles (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} = .ok code := by rfl

theorem simple (scope : EnvId) : Callable.Simple (slots scope) code :=
  .concise rfl rfl rfl rfl rfl rfl rfl .null rfl


variable {h : Heap} {c : Cell} {scope eid : EnvId} {r home : Realm} {fn g : ObjectId}

/-- An actual call of the generated arrow, followed by return to the
caller with a suspended argument-list iterator in the heap. -/
theorem call_null (found : h.objects fn = some c)
    (kind : c.flavor = .function (slots scope)) (realm : c.realm = some home)
    (fresh : h.envs eid = none) (freshObject : h.objects g = none)
    (freshState : h.generators g = none) (recv : Value) (args : List Value) :
    ∃ f, f.objects fn = some c ∧
      Runs (ecmaDispatch r) h (invoke fn (.call recv args)) f (.ok .null) := by
  let env := Environment.function (.create fn true scope none)
  let h₁ := {h with envs := fun i => if i = eid then some env else h.envs i, envsBounded := h.envsBounded.update eid env}
  let it : Cell := {base := Ordinary.create (some home.iteratorProto),generatorSlots := some {asynchronous := false}}
  let frame : GeneratorFrame := ⟨{realm := home,generator := some g},fun _ => listIteratorBody home args⟩
  let h₂ := (h₁.set g it).storeFrame g (some frame)
  let ctx : ExecutionContext :=
    {realm := home,function := some fn,lexical := some eid,variableEnv := some eid}
  let start := {h₂ with contexts := ctx :: h.contexts}
  refine ⟨h₂,?_,.step (.invoke found
    (Callable.call_dispatch kind realm (compiles _ _) _ _ _) ?_) .done⟩
  · exact Callable.Extends.alloc (h := h₁) freshObject it _ _ found
  refine .step (.newEnv fresh) ?_
  refine withContext_restores _ h₁ start ctx _ _ ?_
  apply Runs.expose_normal
  refine .step .contexts (.step .resolve (.step .resolve ?_))
  refine .step (.alloc freshObject) (.step .contexts (.step .resolve ?_))
  refine .step .contexts (.step .replaceContexts ?_)
  refine .step .contexts (.step .replaceContexts (.saveGenerator freshState ?_))
  exact .step .replaceContexts (.step .contexts (.step .replaceTop .done))


variable {P : ObjectId → Prop}

def events (h f : Heap) (fn : ObjectId) (k : Key) (keys : List Key) (recv : Value)
    (args : List Value) (out : Outcome Value) : List Invocation :=
  [⟨h,h,normal fn .extensible false⟩, ⟨h,h,normal fn (.own k) none⟩,
   ⟨h,f,.answer fn (.call recv args) out⟩,
   ⟨f,f,normal fn .ownKeys keys⟩, ⟨f,f,normal fn .extensible false⟩]

/-- The non-extensibility observation precedes the observation of
absence. The key set is observed in the changed heap after the call. -/
theorem interleaved {f : Heap} {out : Outcome Value} {k : Key} {recv : Value} {args : List Value}
    (zone : Callable.Zone {} P h) (mem : P fn) (found : h.objects fn = some c)
    (active : c.callable = true) (closed : c.base.extensible = false) (miss : c.base.own k = none)
    (after : f.objects fn = some c)
    (invokeRun : Runs (ecmaDispatch r) h (exposeThrow (Callable.caller r h.contexts)
      (invoke fn (.call recv args))) f out)
    (allow : Callable.Permit P (ecmaDispatch r) h fn (.call recv args)) :
    let ops := events h f fn k c.base.ownPropertyKeys recv args out
    Trace r (ecmaDispatch r) (fun _ => False) h ops f ∧
      Callable.Conforms {} P (ecmaDispatch r) initial h ops f := by
  intro ops
  have kind := (zone.atObject mem found).1
  have read (a : Heap) (live : a.objects fn = some c) {α : Type} (m : Method α) (x : α)
      (shared : Callable.Common m) (ess : essential m = true) (has : hasMethod c m = true)
      (input : wellTyped a m) (body : ordinaryBody fn c m = some (.done x)) :
      realized r (ecmaDispatch r) ⟨a,a,normal fn m x⟩ := by
    refine ⟨⟨ess,⟨_,live,has⟩,Runs.expose_normal _ ?_⟩,input⟩
    exact .step (.invoke live ((kind.common shared _).trans body) .done) .done
  have ext (a : Heap) (live : a.objects fn = some c) :=
    read a live .extensible false True.intro rfl rfl True.intro (by rw [← closed];rfl)
  have own := read h found (.own k) none True.intro rfl rfl True.intro (by rw [← miss];rfl)
  have keys := read f after .ownKeys c.base.ownPropertyKeys True.intro rfl rfl True.intro rfl
  have call : realized r (ecmaDispatch r) ⟨h,f,.answer fn (.call recv args) out⟩ :=
    ⟨⟨rfl,⟨_,found,active⟩,invokeRun⟩,True.intro⟩
  have trace : Trace r (ecmaDispatch r) (fun _ => False) h ops f :=
    .cons (.inl (ext h found)) (.cons (.inl own) (.cons (.inl call)
      (.cons (.inl keys) (.cons (.inl (ext f after)) .nil))))
  refine ⟨trace,(Callable.ecma_histories zone trace ?_).1⟩
  intro ev seen
  simp only [ops,events,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl|rfl|rfl|rfl|rfl
  all_goals
    exact ⟨mem,True.intro,True.intro,by first | exact fun _ => allow | exact fun no => (no True.intro).elim⟩


variable {k : Key}

theorem arrow_history (zone : Callable.Zone {} P h) (mem : P fn) (found : h.objects fn = some c)
    (active : c.callable = true) (closed : c.base.extensible = false) (miss : c.base.own k = none)
    (kind : c.flavor = .function (slots scope)) (realm : c.realm = some home)
    (fresh : h.envs eid = none) (freshObject : h.objects g = none)
    (freshState : h.generators g = none) (recv : Value) (args : List Value) :
    ∃ f, let ops := events h f fn k c.base.ownPropertyKeys recv args (.ok .null)
         Trace r (ecmaDispatch r) (fun _ => False) h ops f ∧
           Callable.Conforms {} P (ecmaDispatch r) initial h ops f := by
  obtain ⟨f,after,run⟩ := call_null (r := r) found kind realm fresh freshObject freshState recv args
  exact ⟨f,interleaved zone mem found active closed miss after (Runs.expose_normal _ run)
    ((Callable.permit_call found kind realm (compiles _ _) recv args).mpr
      ((simple scope).framed _ _))⟩

theorem class_history {s : FunctionSlots} {err : ObjectId} {compiled : FunctionCode}
    (zone : Callable.Zone {} P h) (mem : P fn) (found : h.objects fn = some c)
    (ctor : c.constructor = true) (closed : c.base.extensible = false) (miss : c.base.own k = none)
    (kind : c.flavor = .function s) (realm : c.realm = some home) (isClass : s.classConstructor = true)
    (ok : compileFunction home s {} = .ok compiled) (fresh : h.envs eid = none)
    (free : h.objects err = none) (recv : Value) (args : List Value) :
    ∃ f, let ops := events h f fn k c.base.ownPropertyKeys recv args (.error (.thrown (.object err)))
         f.objects err = some (errorCell (home.errorProto (.native .typeError))) ∧
           Trace r (ecmaDispatch r) (fun _ => False) h ops f ∧
           Callable.Conforms {} P (ecmaDispatch r) initial h ops f := by
  have run := class_call_throws found kind realm isClass ok r recv args fresh free
  have active := (zone.atObject mem found).1.calls ctor
  refine ⟨_,?_,interleaved zone mem found active closed miss ?_ (Runs.expose_thrown _ run)
    ((Callable.permit_call found kind realm ok recv args).mpr
      (Callable.class_call isClass compiled recv args))⟩
  · simp [Heap.set]
  have different : fn ≠ err := by rintro rfl; rw [free] at found;contradiction
  simp [Heap.set,different,found]

end Checks.InvariantCallable
