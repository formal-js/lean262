module

public import Ecma262.Runtime.Intrinsics

@[expose] public section

namespace Ecma262.Runtime
variable {h : Heap} {fn obj : ObjectId} {r : Realm}

/-- Calling Map without new restores the original execution context
and propagates a TypeError, independently of the argument list. -/
theorem map_requires_new (found : h.objects fn = some c)
    (kind : c.flavor = .builtin .mapCtor) (realm : c.realm = some r)
    (recv : Value) (args : List Value) (caller : Realm) (fresh : h.objects err = none) :
    Runs (runtimeDispatch caller) h (invoke fn (.call recv args))
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let start := {h with contexts := ctx :: h.contexts}
  let finish := start.set err (errorCell (r.errorProto (.native .typeError)))
  refine .step (.invoke found (body := withContext ctx (exposeThrow r (Program.raise .typeError)))
    ?_ (withContext_restores _ h finish ctx _ _ ?_)) .done
  · simp [runtimeDispatch,kind,builtinBody,realm,builtinCall,ctx]
  · exact Runs.expose_fault r (h' := start) (kind := .typeError) (o := err) .done fresh

/-- A complete dispatch through [[Call]] to Map.prototype.set writes the
receiver and returns the same object, even for a cross-realm caller. -/
theorem map_set_call (found : h.objects fn = some f)
    (kind : f.flavor = .builtin (.map .set)) (realm : f.realm = some r)
    (recv : h.objects obj = some c) (entries : c.mapData = some xs)
    (k v : Value) (caller : Realm) :
    Runs (runtimeDispatch caller) h (invoke fn (.call (.object obj) [k,v]))
      (h.set obj {c with mapStorage := some (.load (Collections.put k v xs))}) (.ok (.object obj)) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let start := {h with contexts := ctx :: h.contexts}
  let finish := start.set obj {c with mapStorage := some (.load (Collections.put k v xs))}
  refine .step (.invoke found (body := withContext ctx (exposeThrow r (ClosureIterators.mapMethod r .set (.object obj) [k,v])))
    ?_ (withContext_restores _ h finish ctx _ _ ?_)) .done
  · simp [runtimeDispatch,kind,builtinBody,realm,builtinCall,ctx]
  · apply Runs.expose_normal
    have live : start.objects obj = some c := recv
    refine .step (.read live) ?_
    simp only [Program.bind, entries]
    refine .step (.read live) ?_
    refine .step (.write live) .done

theorem map_finished_stays_done (kind : Collections.IterKind) (xs more : Collections.MapData) :
    Collections.mapNext kind (xs ++ more) .finished = (none,.finished) := rfl

theorem set_finished_stays_done (pairs : Bool) (xs more : Collections.SetData) :
    Collections.setNext pairs (xs ++ more) .finished = (none,.finished) := rfl

theorem disjoint_closes_on_hit (it : IteratorRecord) (xs : Collections.SetData) (k : Value)
    (hit : Collections.setHas xs k = true) :
    Collections.advance xs (Collections.afterKey it .disjoint [] xs (some k)) =
      .closeIterator it (.flag false) := by
  simp [Collections.afterKey, hit, Collections.advance]

theorem superset_closes_on_miss (it : IteratorRecord) (xs : Collections.SetData) (k : Value)
    (miss : Collections.setHas xs k = false) :
    Collections.advance xs (Collections.afterKey it .superset [] xs (some k)) =
      .closeIterator it (.flag false) := by
  simp [Collections.afterKey, miss, Collections.advance]

end Ecma262.Runtime
