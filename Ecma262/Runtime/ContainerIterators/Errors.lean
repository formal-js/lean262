module

public import Ecma262.Runtime.ContainerIterators.ArrayGrowth
public import Ecma262.Runtime.ContainerIterators.Prototypes

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open StandardConstructors.Generic (pushed)
open Collections

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {h : Heap} {o g fn err : ObjectId} {c source : Cell} {n : Nat}
    {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def raised (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

theorem mismatch {op : Builtin} {args : List Value} {recv : Value}
    (installed : Installed h fn r op) (fresh : h.objects err = none)
    (bad : Runs (ecmaDispatch caller opts host policy) (pushed r h fn)
      (builtinCall r fn op recv args opts) (pushed r h fn) (.error (.fault .typeError))) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (raised r h err) (.error (.thrown (.object err))) := by
  obtain ⟨m,live,owner,code,yes⟩ := installed.live
  let ctx : ExecutionContext := {realm := r,function := some fn}
  refine .step (.read live) ?_
  simp only [Program.bind,yes,ite_true]
  refine .step (.invoke live (body := withContext ctx (exposeThrow r
    (builtinCall r fn op recv args opts))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,code,builtinBody,owner,ctx]
  · exact withContext_restores _ h _ ctx _ _ (bad.expose_fault r (o := err) fresh)

theorem prototype_not_iterator {kind : Family} (installed : Installed h fn r kind.code)
    (live : h.objects (kind.proto r) = some (kind.tagged r fn))
    (fresh : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) (.object (kind.proto r)) args)
      (raised r h err) (.error (.thrown (.object err))) := by
  apply mismatch installed fresh
  have seen : (pushed r h fn).objects (kind.proto r) = some (kind.tagged r fn) := live
  cases kind <;> exact .step (.read seen) .done

theorem bad_source {q : Mode α} (installed : Installed h fn r q.method)
    (found : h.objects o = some c) (missing : q.slot c = none)
    (fresh : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args)
      (raised r h err) (.error (.thrown (.object err))) := by
  apply mismatch installed fresh
  have seen : (pushed r h fn).objects o = some c := found
  cases q <;> refine .step (.read seen) ?_ <;> simp only [Mode.slot] at missing <;>
    simp only [Program.bind,missing] <;> exact .done

theorem wrong_brand {wanted : Mode α} {actual : Mode β} {owner : Realm} {state : GeneratorState}
    (installed : Installed h fn r wanted.successor)
    (live : h.objects g = some (actual.cell owner state)) (different : actual.tag ≠ wanted.tag)
    (fresh : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      (raised r h err) (.error (.thrown (.object err))) := by
  apply mismatch installed fresh
  have seen : (pushed r h fn).objects g = some (actual.cell owner state) := live
  have eq : builtinCall r fn wanted.successor (.object g) args opts =
      ClosureIterators.next r wanted.tag (.object g) := by cases wanted <;> rfl
  rw [eq]
  refine .step (.read seen) ?_
  simp [Program.bind,Mode.cell,ClosureIterators.brand_eq,different]
  exact .done

/-- A typed receiver takes the ValidateTypedArrayBounds path, even
for keys. The fault precedes both the increment and the done transition. -/
theorem detached {view : TypedArraySlots} {buffer : BufferSlots} {back : Cell} {kind : IterKind}
    (method : Installed h fn r .arrayNext) (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,n,kind⟩)
    (present : h.objects o = some source) (typed : source.typedArray = some view)
    (backing : h.objects view.buffer = some back) (metadata : back.buffer = some buffer)
    (gone : buffer.detached = true) (fresh : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      (raised r h err) (.error (.thrown (.object err))) ∧
      (raised r h err).objects g = some c := by
  refine ⟨mismatch method fresh ?_,(h.get_other _ _ _ (decidedFresh fresh found)).trans found⟩
  have seen : (pushed r h fn).objects o = some source := present
  apply Array.thrown_length (h := pushed r h fn) found slot seen
  unfold Array.measure
  rw [typed]
  refine .step (.read seen) ?_
  simp only [Program.bind,typed]
  refine .step (.read backing) ?_
  simp only [Program.bind,metadata]
  refine .step .resolve ?_
  simp only [Program.bind,gone,ite_true]
  exact .done

end Ecma262.Runtime.ContainerIterators
