import Ecma262.Runtime.Destructuring

namespace Checks.Destructuring
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Destructuring
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h' : Heap}

theorem empty_object_coercion (env : Option EnvId) :
    objectPattern r false [] none .null env = .raise .typeError := rfl

theorem default_only_undefined (e : PatternElement) (v : Value) (h : v ≠ .undefined) :
    defaultValue r e v = .done v := by simp [defaultValue,h]; rfl

theorem anonymous_binding (n : JSString) (expr : Evaluation) (named : JSString → Program Value) :
    defaultValue r ⟨.bindingName n,some (.anonymous expr named)⟩ .undefined = named n := rfl

theorem anonymous_assignment (n : JSString) (target expr : Evaluation)
    (named : JSString → Program Value) :
    defaultValue r ⟨.expression target (some n),some (.anonymous expr named)⟩ .undefined = named n := rfl

theorem nested_default (p : BindingPatternCode) (expr : Evaluation)
    (named : JSString → Program Value) :
    defaultValue r ⟨.binding p,some (.anonymous expr named)⟩ .undefined = evalValue r expr := rfl

theorem nested_assignment_target (cfg : Grammar.Config) (p : IR.Pattern) :
    production cfg .DestructuringAssignmentTarget [.assignment p] =
      .ok (.target (.assignment p)) := rfl

theorem reject_nested_object_rest (cfg : Grammar.Config) (p : IR.Pattern) :
    production cfg .AssignmentRestProperty [.part (.word [46,46,46]),.target (.assignment p)] =
      .error .syntaxError := rfl

theorem allow_nested_array_rest (cfg : Grammar.Config) (p : IR.Pattern) :
    production cfg .AssignmentRestElement [.part (.word [46,46,46]),.target (.assignment p)] =
      .ok (.rest (.assignment p)) := rfl

theorem reject_legacy_target (x : Syntax.Expr) (legacy : x.target = .webCompat) :
    assignmentTarget (.part (.expression x)) = .error .syntaxError := by
  simp [assignmentTarget,legacy]

theorem computed_name_counts (a b : JSString) (expr : IR.Code) :
    let ps : List IR.PatProperty := [.mk (.computed expr) (.mk (.bindingName a) none)]
    let p : IR.Pattern := .object false ps (some (.bindingName b))
    objectCode false true ps (some (.bindingName b)) = .binding p ∧
      p.names = [a,b] ∧ p.containsExpression = true := ⟨rfl,rfl,rfl⟩

theorem target_before_property_read (source : Value) (k : Key) :
    let e : PatternElement := ⟨.expression (.raise .rangeError) none,none⟩
    keyed r false none e source k = .raise .rangeError := rfl

theorem assignment_returns_rhs (p : IR.Pattern) (rhs : Syntax.Expr) (v : Value)
    (got : Runs δ h (evalValue r (rhs.eval r)) h₁ (.ok v))
    (assigned : Runs δ h₁ (p.denote r v none) h' (.ok ())) :
    Runs δ h (({code := .destructure p rhs.code} : Syntax.Expr).eval r) h' (.ok (.value v)) := by
  apply Runs.bind_normal got
  apply Runs.bind_normal assigned
  exact .done

theorem initialized_binding (env : EnvId) (d : Declarative) (kind : BindingKind)
    (name : JSString) (v : Value)
    (live : h.envs env = some (.declarative d)) (uninit : d.bindings name = some ⟨kind,none⟩) :
    Runs δ h (initializeBoundName r true name v (some env))
      {h with envs := (fun i => if i = env then some (.declarative (d.put name (some ⟨kind,some v⟩)))
            else h.envs i),
                envsBounded := EnvsBounded.update (Heap.envsBounded h) env (.declarative (d.put name (some ⟨kind,some v⟩)))}
        (.ok ()) := by
  refine .step (.readEnv live) ?_
  simp only [Program.bind,bindingTarget,uninit]
  exact .step (.writeEnv live) .done

theorem keyed_binding (env : EnvId) (d : Declarative) (kind : BindingKind)
    (name : JSString) (obj : ObjectId) (k : Key) (ctx : ExecutionContext) (rest : ContextStack)
    (stack : h.contexts = ctx :: rest)
    (live : h.envs env = some (.declarative d)) (uninit : d.bindings name = some ⟨kind,none⟩)
    (readKey : Executes δ h (.invoke obj (.get k (.object obj))) h₁ (.ok .undefined))
    (after : h₁.envs env = some (.declarative d)) :
    let e : PatternElement := ⟨.bindingName name,some (.expression (.done (.value .null)))⟩
    Runs δ h (keyed r true (some env) e (.object obj) k)
      {h₁ with envs := (fun i => if i = env then some (.declarative (d.put name (some ⟨kind,some .null⟩)))
            else h₁.envs i),
                 envsBounded := EnvsBounded.update (Heap.envsBounded h₁) env (.declarative (d.put name (some ⟨kind,some .null⟩)))}
        (.ok ()) := by
  intro e
  refine .step .contexts ?_
  simp only [Program.bind,stack]
  refine .step .resolve (.step .resolve ?_)
  refine .loop (response := .ok ⟨.binding env name,true⟩) (h' := h) (.stop ?_) ?_
  · refine .step (.readEnv live) ?_
    simp only [Program.bind,hasBinding,Declarative.hasBinding,uninit]
    exact .done
  · refine .step readKey (.step (.readEnv after) ?_)
    simp only [Program.bind,bindingTarget,uninit]
    exact .step (.writeEnv after) .done

theorem done_no_return (it : IteratorRecord) (out : Outcome Unit) :
    finishIterator r (it.finish,out) = .endWith out := rfl

theorem exhausted_default (it : IteratorRecord) (err : Abrupt) :
    let e : PatternElement := ⟨.assignment ⟨fun _ => .done ()⟩,some (.expression (.fail err))⟩
    iteratorElement r false none it.finish e = .done (it.finish,.error err) := rfl

theorem throw_before_next (it : IteratorRecord) (err : Abrupt) :
    let e : PatternElement := ⟨.expression (.fail err) none,none⟩
    iteratorElement r false none it e = .done (it,.error err) := rfl

section Iterator
variable {obj fn result : ObjectId} {f : Cell}
  (live : h.objects fn = some f) (callable : f.callable = true)
  (next : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.ok (.object result)))
  (openResult : Executes δ h₁ (.invoke result (.get (key "done") (.object result))) h₂ (.ok (.boolean false)))

include live callable next openResult in
theorem elision_avoids_value :
    let it : IteratorRecord := ⟨obj,.object fn,false⟩
    Runs δ h (elision r it 1) h₂ (.ok (it,.ok ())) := by
  intro it
  simp only [elision,Std.Legacy.Range.forIn_eq_forIn_range']
  refine .step (.read live) ?_
  simp only [Program.bind,callable]
  exact .step next (.step openResult .done)

include live callable next openResult in
theorem value_getter_throws (err : Abrupt) (e : AssignmentPatternCode)
    (abrupt : Executes δ h₂ (.invoke result (.get (key "value") (.object result))) h' (.error err)) :
    let it : IteratorRecord := ⟨obj,.object fn,false⟩
    Runs δ h (iteratorElement r true none it ⟨.assignment e,none⟩) h' (.ok (it.finish,.error err)) := by
  intro it
  refine .step (.read live) ?_
  simp only [Program.bind,callable]
  exact .step next (.step openResult (.step abrupt .done))

include live callable next openResult in
theorem failing_initializer_still_open (err : Abrupt) (e : AssignmentPatternCode)
    (missing : Executes δ h₂ (.invoke result (.get (key "value") (.object result))) h' (.ok .undefined)) :
    let it : IteratorRecord := ⟨obj,.object fn,false⟩
    let element : PatternElement := ⟨.assignment e,some (.expression (.fail err))⟩
    Runs δ h (iteratorElement r true none it element) h' (.ok (it,.error err)) := by
  intro it element
  refine .step (.read live) ?_
  simp only [Program.bind,callable]
  exact .step next (.step openResult (.step missing .done))

theorem close_failure_priority (err closing : Abrupt)
    (closed : Executes δ h (.invoke obj (.get (key "return") (.object obj))) h' (.error closing)) :
    Runs δ h (finishIterator r (⟨obj,.object fn,false⟩,.error err)) h'
      (.error (match err with | .returned _ => closing | _ => err)) := by
  cases err <;> exact .step closed .done

theorem empty_rest_allocates (it : IteratorRecord) (array : ObjectId) (p : AssignmentPatternCode)
    (fresh : h.objects array = none)
    (nested : Runs δ (h.set array {base := arrayBase (some r.arrayProto) 0,flavor := .array})
      (p.assign (.object array)) h' (.ok ())) :
    Runs δ h (iteratorRest r false none it.finish (.assignment p)) h' (.ok (it.finish,.ok ())) := by
  refine .step (.alloc fresh) ?_
  refine .loop (response := .ok (it.finish,.ok ())) (h' := h.set array
    {base := arrayBase (some r.arrayProto) 0,flavor := .array}) (.stop .done) ?_
  apply Runs.bind_normal nested.capture
  exact .done

end Iterator
section ObjectRest
def restSource (getter : ObjectId) (value : Value) : Cell :=
  let a := (Ordinary.create none).put (key "a") ⟨.accessor (some getter) none,true,true⟩
  let b := a.put (key "b") ⟨.accessor (some getter) none,false,true⟩
  {base := b.put (.sym ⟨7⟩) ⟨.data value false,true,false⟩}

/-- The excluded getter and non-enumerable getter are never called. The
remaining enumerable symbol is copied as writable and configurable,
then the binding receives the new object's identity. -/
theorem rest_binding_copies_symbol (src getter dst : ObjectId) (v : Value)
    (env : EnvId) (d : Declarative) (name : JSString) (ctx : ExecutionContext) (rest : ContextStack)
    (stack : h.contexts = ctx :: rest) (live : h.envs env = some (.declarative d))
    (uninit : d.bindings name = some ⟨.immutableBinding true,none⟩)
    (source : h.objects src = some (restSource getter v)) (fresh : h.objects dst = none) :
    let base := Ordinary.create (some r.objectProto)
    let filled := base.put (.sym ⟨7⟩) ⟨.data v true,true,true⟩
    let h₁ := h.set dst {base}
    let h₂ := h₁.set dst {base := filled}
    let updated := d.put name (some ⟨.immutableBinding true,some (.object dst)⟩)
    Runs (objectDispatch r) h (objectRest r true (some env) (.bindingName name)
      (.object src) [key "a"])
        {h₂ with envs := fun i => if i = env then some (.declarative updated) else h₂.envs i, envsBounded := h₂.envsBounded.update env (.declarative updated)} (.ok ()) := by
  intro base filled h₁ h₂ updated
  have ne : src ≠ dst := by intro eq; subst src; rw [fresh] at source; contradiction
  have srcLive : h₁.objects src = some (restSource getter v) := by
    rw [Heap.get_other h _ _ _ ne,source]
  have dstLive : h₁.objects dst = some {base} := Heap.get_set _ _ _
  have still : h₂.envs env = some (.declarative d) := live
  refine .step .contexts ?_
  simp only [Program.bind,stack]
  refine .step .resolve (.step .resolve ?_)
  refine .loop (response := .ok ⟨.binding env name,true⟩) (h' := h) (.stop ?_) ?_
  · refine .step (.readEnv live) ?_
    simp only [Program.bind,hasBinding,Declarative.hasBinding,uninit]
    exact .done
  refine .step (.alloc fresh) ?_
  have order : (restSource getter v).base.ownPropertyKeys = [key "a",key "b",.sym ⟨7⟩] := by
    change (restSource ⟨0⟩ .undefined).base.ownPropertyKeys = _
    decide +kernel
  refine .step (.invoke srcLive (body := .done [key "a",key "b",.sym ⟨7⟩]) ?_ .done) ?_
  · rw [← order]; rfl
  refine .step (.invoke srcLive (body := .done (some ⟨.accessor (some getter) none,false,true⟩))
    rfl .done) ?_
  refine .step (.invoke srcLive (body := .done (some ⟨.data v false,true,false⟩)) rfl .done) ?_
  refine .step (.invoke srcLive (body := ordinaryGet src (.sym ⟨7⟩) (.object src)) rfl
    (.step (.invoke srcLive (body := .done (some ⟨.data v false,true,false⟩)) rfl .done) .done)) ?_
  refine .step (.invoke dstLive (body := saveChange dst {base} (true,filled))
    rfl (.step (.write dstLive) .done)) ?_
  refine .step (.readEnv still) ?_
  simp only [Program.bind,bindingTarget,uninit]
  exact .step (.writeEnv still) .done

theorem rest_target_throws_before_allocating (err : Abrupt) (v : Value) (keys : List Key) :
    objectRest r true none (.expression (.fail err) none) v keys = .fail err := rfl

end ObjectRest
end Checks.Destructuring
