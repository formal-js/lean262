module

public import Ecma262.CollectionCost.GroupingResult

@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Ecma262.Runtime
variable {r : Realm} {h f : Heap} {fn : ObjectId} {c : Cell}
  {recv : Value} {args : List Value} {out : Outcome Value} {δ : Dispatch}
  {caller : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- The compiled body chooses the indexed loop, including omitted and surplus arguments. -/
theorem selected (r : Realm) (fn : ObjectId) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) :
    builtinCall r fn .mapGroupBy recv args opts = indexed r (argument args 0) (argument args 1) := rfl

theorem selected_iff :
    Runs δ h (builtinCall r fn .mapGroupBy recv args opts) f out ↔
      Runs δ h (mapGroupBy r (argument args 0) (argument args 1)) f out := by
  rw [selected,indexed_iff]

theorem exposed (items cb : Value) :
    Runs δ h (exposeThrow r (indexed r items cb)) f out ↔
    Runs δ h (exposeThrow r (mapGroupBy r items cb)) f out := by
  simp only [exposeThrow,Bind.bind,Conventions.steps_iff,SumProof.captured_iff,indexed_iff]

/-- Compare the real invocation with execution of the list-based algorithm
under the same dispatcher, including nested calls, throw materialization and
execution context restoration. -/
theorem invoke_groupBy (live : h.objects fn = some c)
    (flavor : c.flavor = .builtin .mapGroupBy) (owner : c.realm = some r) :
    Runs dispatch h (invoke fn (.call recv args)) f out ↔
    Runs dispatch h (withContext {realm := r, function := some fn}
      (exposeThrow r (mapGroupBy r (argument args 0) (argument args 1)))) f out := by
  let impl := withContext {realm := r, function := some fn}
    (exposeThrow r (indexed r (argument args 0) (argument args 1)))
  have body : (dispatch).body h.contexts fn c (.call recv args) = some impl := by
    simp only [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some,selected]
    rfl
  rw [StringInstances.invoke_iff live body]
  simp only [impl,GlobalAudit.restored,exposed]

end Ecma262.CollectionCost.Grouping
