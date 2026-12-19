import Ecma262.Runtime.ArrayFolds

namespace Ecma262.Runtime.ArrayFolds.Checks
open StandardConstructors.Generic Sparse Flatten

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h : Heap} {o err : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The same Pop function serves as a predicate on the same receiver.
Every predicate returns undefined, but its effects are visible even for
findIndex after the first call has shortened the receiver. -/
theorem three_holes (ins : Flatten.Installed r h) (found : h.objects o = some (sized 3 true)) :
    ∃ pop, ∀ d ix, ∃ last c,
      Runs dispatch h (publicCall r (Operation.find d ix).label (.object o)
        [.object pop,.object o]) last
          (.ok (if ix then .number (Number.ofInt (-1)) else .undefined)) ∧
      last.objects o = some c ∧ c.base.own lengthKey =
        some (ArrayInstances.lengthProp 0 true) := by
  obtain ⟨cb,pop⟩ := pop_entry ins
  refine ⟨cb,?_⟩
  intro d ix
  obtain ⟨last,c,ran,live,shape,_⟩ := find_pop (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins pop (sized_shape 3) found (by decide) d ix
  exact ⟨last,c,ran,live,shape.len⟩

/-- Pop is callable but may not run on an empty or all-hole reduction.
The sole difference between these calls is the argument count. -/
theorem missing (ins : Flatten.Installed r h) {n : Nat} (small : n < 2^32)
    (found : h.objects o = some (sized n true)) (fresh : h.objects err = none) :
    ∃ cb, ∀ d,
      Runs dispatch h (publicCall r (Operation.reduce d).label (.object o)
        [.object cb,.undefined]) h (.ok .undefined) ∧
      Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb])
        (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨cb,pop⟩ := pop_entry ins
  exact ⟨cb,fun d => ⟨reduce_seed ins pop (sized_shape n) found small d .undefined,
    reduce_no_seed ins pop (sized_shape n) found small d fresh⟩⟩

/-- With a present undefined at index 0, the very same two calls reverse
their success and failure: omitting the seed uses the element directly,
whereas passing it invokes Pop with undefined this. -/
theorem present_undefined (ins : Flatten.Installed r h)
    (found : h.objects o = some (inserted .undefined)) (fresh : h.objects err = none) :
    ∃ cb, ∀ d,
      Runs dispatch h (publicCall r (Operation.reduce d).label (.object o)
        [.object cb,.undefined]) (h.set err (errorCell (r.errorProto (.native .typeError))))
          (.error (.thrown (.object err))) ∧
      Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb])
        h (.ok .undefined) := by
  obtain ⟨cb,pop⟩ := pop_entry ins
  exact ⟨cb,fun d => ⟨explicit_seed_calls ins pop found d .undefined fresh,
    first_is_seed ins pop found d⟩⟩

example : indices false 4 = [0,1,2,3] ∧ indices true 4 = [3,2,1,0] := by decide +kernel

end Ecma262.Runtime.ArrayFolds.Checks
