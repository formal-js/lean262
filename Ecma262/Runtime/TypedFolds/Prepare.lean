module

public import Ecma262.Runtime.TypedFolds.Resize

@[expose] public section

namespace Ecma262.Runtime.TypedFolds.Resize
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {a b fn cb : ObjectId} {n i : Nat} {old : List Memory.Bytes}
local notation "dispatch" => ecmaDispatch caller opts

theorem prepareWith
    (method : WeakConstructors.Entry r h fn (.arrayBuffer .resize) (lit "resize") 1 false)
    (src : h.objects a = some (view r b)) (back : h.objects b = some (cell r 2 []))
    (fresh : h.objects cb = none) :
    Runs dispatch h (boundFunctionCreate fn (.object b) [.number (Number.ofInt 0)])
      (h.set cb (callback r fn b)) (.ok cb) ∧
      Scene r (h.set cb (callback r fn b)) a b fn cb 2 [] := by
  obtain ⟨c,found,_,tag,_,ctor,proto,_⟩ := method.live
  have neq : ∀ {o : ObjectId} {c : Cell}, h.objects o = some c → o ≠ cb := by
    intro o _ seen same; subst o; rw [fresh] at seen; contradiction
  have ab : a ≠ b := by
    intro same; subst a; rw [back] at src
    have eq := congrArg Cell.typedArray (Option.some.inj src)
    contradiction
  have fb : fn ≠ b := by
    intro same; subst fn; rw [back] at found
    rw [← Option.some.inj found] at tag
    contradiction
  refine ⟨?_,method.after (Heap.get_other _ _ _ _ (neq found)),Heap.get_set ..,
    (Heap.get_other _ _ _ _ (neq src)).trans src,
    (Heap.get_other _ _ _ _ (neq back)).trans back,ab,(neq back).symm,fb⟩
  have selected : (dispatch).body h.contexts fn c (.getProto) =
      some (.done (some r.functionProto)) := by
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,proto]
  unfold boundFunctionCreate
  apply Runs.bind_normal ((StringInstances.invoke_iff found selected).mpr .done)
  apply Runs.bind_normal (show Runs dispatch h (read fn) h (.ok c) from .step (.read found) .done)
  rw [ctor]
  exact .step (.alloc fresh) .done

theorem prepare {access : SharedAccess} (ins : BufferConstructors.Record r h false access)
    (src : h.objects a = some (view r b)) (back : h.objects b = some (cell r 2 []))
    (fresh : h.objects cb = none) :
    ∃ fn, Runs dispatch h (boundFunctionCreate fn (.object b) [.number (Number.ofInt 0)])
      (h.set cb (callback r fn b)) (.ok cb) ∧
      Scene r (h.set cb (callback r fn b)) a b fn cb 2 [] := by
  obtain ⟨fn,label,_,eq,method⟩ := ins.methods (lit "resize",some 1,.resize) (by decide +kernel)
  have nm : label = lit "resize" := Subtype.ext eq
  subst label
  exact ⟨fn,prepareWith method src back fresh⟩

end Ecma262.Runtime.TypedFolds.Resize
