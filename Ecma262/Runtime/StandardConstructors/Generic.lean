module

public import Ecma262.Runtime.StandardConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2200

def methodsUsed : List ArrayMethod := [
  .getAt,.copyWithin,.every,.fill,.filter,.find,.findIndex,.findLast,.findLastIndex,
  .forEach,.includes,.indexOf,.join,.lastIndexOf,.map,.reduce,.reduceRight,
  .reverse,.some,.toLocaleString,.toReversed,.toSpliced]

def receiverCell : Cell := {base := Ordinary.create none}

variable {r caller : Realm} {h : Heap} {o fresh cb : ObjectId} {fn : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem ordinary (found : h.objects o = some receiverCell) (r : Realm) :
    let dispatch := ecmaDispatch caller opts host policy
    Runs dispatch h (isArray (.object o)) h (.ok false) ∧
      Runs dispatch h (receiver r (.object o)) h (.ok (o,0)) := by
  intro δ
  have lookup : Runs δ h (get o lengthKey) h (.ok .undefined) := by
    refine .step (.invoke found (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
    exact .step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke found (body := .done none) rfl .done) .done)
  refine ⟨.step (.invoke found (body := .done false) rfl .done) .done,?_⟩
  have length : Runs δ h (lengthOfArrayLike r o) h (.ok 0) := by
    apply Runs.bind_normal lookup
    exact .done
  exact Runs.bind_normal (k := fun n => .done (o,n)) length .done

def arguments (cb : ObjectId) : ArrayMethod → List Value
  | .every | .filter | .find | .findIndex | .findLast | .findLastIndex | .forEach
  | .map | .some => [.object cb]
  | .reduce | .reduceRight => [.object cb,.undefined]
  | _ => []

def returns (o fresh : ObjectId) : ArrayMethod → Value
  | .every => .boolean true
  | .includes | .some => .boolean false
  | .copyWithin | .fill | .reverse => .object o
  | .map | .filter | .toReversed | .toSpliced => .object fresh
  | .indexOf | .lastIndexOf | .findIndex | .findLastIndex => missingIndex
  | .toLocaleString | .join => .string JSString.empty
  | _ => .undefined

def after (r : Realm) (h : Heap) (fresh : ObjectId) : ArrayMethod → Heap
  | .map | .filter | .toReversed | .toSpliced => h.set fresh (ArrayInstances.initial r 0)
  | _ => h

theorem programs (r : Realm) (obj : ObjectId) (op : ArrayMethod) (used : op ∈ methodsUsed)
    (found : h.objects o = some receiverCell) (callback : h.objects cb = some fn)
    (ok : fn.callable = true) (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h
      (builtinCall r obj (.array op) (.object o) (arguments cb op) opts)
      (after r h fresh op) (.ok (returns o fresh op)) := by
  let δ := ecmaDispatch caller opts host policy
  obtain ⟨plain,len⟩ := ordinary (caller := caller) (opts := opts) (host := host) (policy := policy) found r
  have check : Runs δ h (checkCallback (.object cb)) h (.ok ()) := by
    refine .step (.read callback) ?_
    simp only [Program.bind,ok]
    exact .done
  have create : Runs δ h (arrayCreate r 0) (h.set fresh (ArrayInstances.initial r 0)) (.ok fresh) :=
    .step (.alloc free) .done
  have species : Runs δ h (arraySpeciesCreate r o 0)
      (h.set fresh (ArrayInstances.initial r 0)) (.ok fresh) := by
    apply Runs.bind_normal plain
    exact create
  change Runs δ h (arrayMethod r op (.object o) (arguments cb op)) _ _
  cases op <;> first | exact False.elim (by revert used; decide) | apply Runs.bind_normal len
  all_goals
    try simp only [findViaPredicate,joinIndexedProperties,reducePresent,arguments,argument,Bind.bind,Program.bind_assoc,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  all_goals first
    | exact .done
    | exact Runs.bind_normal check .done
    | exact Runs.bind_normal check (Runs.bind_normal species .done)
    | exact Runs.bind_normal create .done
    | exact .step (.alloc free) .done


/-- The numbered string-named method headings, as opposed to their
symbol aliases. Check the row against StandardObjects.methods below. -/
def headings : Methods := [
    (lit "at",params 1), (lit "concat",variadic 0 (some 1)), (lit "copyWithin",params 2 1),
    (lit "entries",params 0), (lit "every",params 1 1), (lit "fill",params 1 2),
    (lit "filter",params 1 1), (lit "find",params 1 1), (lit "findIndex",params 1 1),
    (lit "findLast",params 1 1), (lit "findLastIndex",params 1 1), (lit "flat",params 0 1),
    (lit "flatMap",params 1 1), (lit "forEach",params 1 1), (lit "includes",params 1 1),
    (lit "indexOf",params 1 1), (lit "join",params 1), (lit "keys",params 0),
    (lit "lastIndexOf",params 1 1), (lit "map",params 1 1), (lit "pop",params 0),
    (lit "push",variadic 0 (some 1)), (lit "reduce",params 1 1), (lit "reduceRight",params 1 1),
    (lit "reverse",params 0), (lit "shift",params 0), (lit "slice",params 2),
    (lit "some",params 1 1), (lit "sort",params 1), (lit "splice",variadic 2),
    (lit "toLocaleString",params 0 2), (lit "toReversed",params 0), (lit "toSorted",params 1),
    (lit "toSpliced",variadic 2), (lit "toString",params 0), (lit "unshift",variadic 0 (some 1)),
    (lit "values",params 0), (lit "with",params 2)]

theorem table (r : Realm) : (methods r)[23]? = some (r.arrayProto,headings) := by rfl

def covered := arrayMethods.filter (fun item => methodsUsed.contains item.2.2)

/-- Even after counting @@iterator separately, the methods witnessed
here cover a strict majority. Each name is counted once. -/
theorem majority :
    (covered.map Prod.fst).Nodup ∧ (covered.map Prod.snd).Nodup ∧
    covered.length = 22 ∧ headings.length + 1 < 2 * covered.length ∧
    ∀ row ∈ covered, row.1 ∈ headings.map Prod.fst := by decide +kernel

/-- Successful calls with an ordinary, null-prototype, property-free
receiver, which is not an Array exotic object. Arguments for callbacks
are provided explicitly. Cases producing arrays use a fresh identity. -/
theorem dispatch {name : JSString} {len : Nat} {op : ArrayMethod}
    (row : (name,len,op) ∈ covered)
    (found : h.objects o = some receiverCell) (callback : h.objects cb = some fn)
    (ok : fn.callable = true) (free : h.objects fresh = none)
    (method : h.objects methodId = some c) (owner : c.realm = some r)
    (code : c.flavor = .builtin (.array op)) (callable : c.callable = true) :
    let δ := ecmaDispatch caller opts host policy
    Runs δ h (isArray (.object o)) h (.ok false) ∧
    Runs δ h (call (.object methodId) (.object o) (arguments cb op))
      (after r h fresh op) (.ok (returns o fresh op)) := by
  intro δ
  have used : op ∈ methodsUsed := List.contains_iff_mem.mp (List.mem_filter.mp row).2
  refine ⟨(ordinary found r).1,?_⟩
  let current : ExecutionContext := {realm := r,function := some methodId}
  let pushed := {h with contexts := current :: h.contexts}
  have run := programs (caller := caller) (opts := opts) (host := host) (policy := policy)
    (h := pushed) r methodId op used found callback ok free
  refine .step (.read method) ?_
  simp only [Program.bind,callable,ite_true]
  apply (StringInstances.invoke_iff method (p := withContext current (exposeThrow r
    (builtinCall r methodId (.array op) (.object o) (arguments cb op) opts))) ?_).mpr
  · have done := withContext_restores δ h _ current _ _ (run.expose_normal r)
    cases op <;> exact done
  · simp [δ,ecmaDispatch,runtimeDispatch,code,builtinBody,owner,current]

end Ecma262.Runtime.StandardConstructors.Generic
