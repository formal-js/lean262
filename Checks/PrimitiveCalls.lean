import Ecma262.Runtime.FunctionExecution
import Ecma262.Runtime.Intrinsics

namespace Checks.PrimitiveCalls
open Ecma262 Ecma262.Runtime

theorem random_in_realm (caller r : Realm) (source : Math.RandomStreams Nat)
    (fn : ObjectId) (h : Heap) (c : Cell) (found : h.objects fn = some c)
    (kind : c.flavor = .builtin .mathRandom) (realm : c.realm = some r)
    (recv : Value) (args : List Value) :
    let next := fun i => if i = r.identity then h.randomCounts i + 1 else h.randomCounts i
    let x := source.stream r.identity (h.randomCounts r.identity)
    Runs (ecmaDispatch caller {} {random := some source}) h (invoke fn (.call recv args))
      {h with randomCounts := next} (.ok (.number x)) ∧
      Math.negative x = false ∧ x.lessThan Number.one = some true := by
  intro next x
  refine ⟨?_,source.range _ _⟩
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let finish := {h with contexts := ctx :: h.contexts,randomCounts := next}
  let body := builtinCall r fn .mathRandom recv args
  refine .step (.invoke found (body := withContext ctx (exposeThrow r body)) ?_
    (withContext_restores _ h finish ctx _ _ ?_)) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,realm,ctx,body]
  · apply Runs.expose_normal
    exact .step (.random (source := source) rfl) .done

theorem new_registry_entry (r : Realm) (h : Heap) (s : SymbolId) (name : JSString)
    (fresh : h.freshSymbol s) (absent : h.registry.find? (fun e => e.key == name) = none) :
    let updated := {h.addSymbol s (some name) with registry := h.registry ++ [⟨name,s⟩]}
    Runs (ecmaDispatch r) h (symbolFor r (.string name)) updated (.ok (.symbol s)) ∧
    Runs (ecmaDispatch r) updated (symbolFor r (.string name)) updated (.ok (.symbol s)) ∧
    updated.symbolDescriptions s = some name := by
  intro updated
  refine ⟨?_,?_,?_⟩
  · refine .step .registry ?_
    simp only [Program.bind,absent]
    exact .step (.register fresh absent) .done
  · apply symbol_for_reuses
    simp only [updated,List.find?_append,absent]
    simp
  · simp [updated,Heap.addSymbol]

theorem bigint_new_throws (caller r : Realm) (fn err nt : ObjectId) (h : Heap) (c : Cell)
    (found : h.objects fn = some c) (kind : c.flavor = .builtin .bigintCtor)
    (constructor : c.constructor = true)
    (realm : c.realm = some r) (free : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch caller) h (invoke fn (.construct args nt))
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let start := {h with contexts := ctx :: h.contexts}
  let finish := start.set err (errorCell (r.errorProto (.native .typeError)))
  refine .step (.invoke found (body := withContext ctx (exposeThrow r (Program.raise .typeError)))
    ?_ (withContext_restores _ h finish ctx _ _ ?_)) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,realm,constructor,builtinConstruct,ctx]
  · exact Runs.expose_fault r (h' := start) (kind := .typeError) (o := err) .done free

end Checks.PrimitiveCalls
