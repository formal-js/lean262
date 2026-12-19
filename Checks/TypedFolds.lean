import Ecma262.Runtime.TypedFolds

namespace Ecma262.Runtime.TypedFolds.Checks
open Resize
open ArrayFolds (Operation)
open TypedPublic (publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {a b cb err : ObjectId} {access : SharedAccess}
local notation "dispatch" => ecmaDispatch caller opts

/-- A single fixture, all six methods. One callback shrinks a two-byte
buffer to zero, leaving an invalid view. The second callback retires an
empty block. Omitting the seed instead uses just one callback. -/
theorem reentrant_resize (ins : TypedConstructors.Abstract r h)
    (buf : BufferConstructors.Record r h false access)
    (af : h.objects a = none) (bf : h.objects b = none) (cf : h.objects cb = none)
    (ab : a ≠ b) (ca : cb ≠ a) (cbn : cb ≠ b) :
    let input := initial r h a b
    ∃ fn, let start := input.set cb (callback r fn b)
          Runs dispatch input (boundFunctionCreate fn (.object b) [.number (Number.ofInt 0)])
            start (.ok cb) ∧
          (∀ d ix, Runs dispatch start
            (publicCall r (Operation.find d ix).label (.object a) [.object cb,.undefined])
            ((start.set b (cell r 0 [[0,0]])).set b (cell r 0 [[0,0],[]]))
            (.ok (if ix then .number (Number.ofInt (-1)) else .undefined))) ∧
          (∀ d, Runs dispatch start
            (publicCall r (Operation.reduce d).label (.object a) [.object cb,.undefined])
            ((start.set b (cell r 0 [[0,0]])).set b (cell r 0 [[0,0],[]])) (.ok .undefined)) ∧
          (∀ d, Runs dispatch start
            (publicCall r (Operation.reduce d).label (.object a) [.object cb])
            (start.set b (cell r 0 [[0,0]])) (.ok .undefined)) := by
  obtain ⟨fn,created,keep,s⟩ := stage (caller := caller) (opts := opts) ins buf af bf cf ab ca cbn
  exact ⟨fn,created,fun d ix => public_twice keep s (.find d ix) .undefined,
    fun d => public_twice keep s (.reduce d) .undefined,fun d => public_once keep s d⟩

/-- Once invalidated, a new invocation on that same view must throw,
regardless of the callback supplied to it. -/
theorem subsequent (ins : TypedConstructors.Abstract r h) (fresh : h.objects err = none)
    (src : h.objects a = some (view r b)) (back : h.objects b = some (cell r 0 [[0,0],[]]))
    (op : Operation) (args : List Value) :
    Runs dispatch h (publicCall r op.label (.object a) args) (typeFailure r h err)
      (.error (.thrown (.object err))) :=
  invalid_at_entry (view := fixedTypedArray b .u8 0 2) (b := slots 0 [[0,0],[]])
    (backing := cell r 0 [[0,0],[]]) ins fresh src rfl back rfl rfl rfl op args

theorem detached (ins : TypedConstructors.Abstract r h) (fresh : h.objects err = none)
    (src : h.objects a = some (view r b))
    (back : h.objects b = some (BufferConstructors.filled r.arrayBufferProto
      {slots 0 [] with data := none})) (op : Operation) (args : List Value) :
    Runs dispatch h (publicCall r op.label (.object a) args) (typeFailure r h err)
      (.error (.thrown (.object err))) :=
  invalid_at_entry (view := fixedTypedArray b .u8 0 2) (b := {slots 0 [] with data := none})
    (backing := BufferConstructors.filled r.arrayBufferProto {slots 0 [] with data := none})
    ins fresh src rfl back rfl rfl rfl op args

example : callbacks true 4 none = [2,1,0] ∧ callbacks true 4 (some .undefined) = [3,2,1,0]
    ∧ callbacks false 4 none = [1,2,3] := ⟨rfl,rfl,rfl⟩

end Ecma262.Runtime.TypedFolds.Checks
