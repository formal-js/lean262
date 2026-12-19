module

public import Ecma262.Runtime.TypedFolds.Scenario

@[expose] public section

namespace Ecma262.Runtime.TypedFolds.Resize
open StandardObjects (own)
open TypedConstructors (Abstract Member)
open ArrayFolds (Operation)
open DataBlocks (zeros)
open TypedPublic (publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {a b fn cb : ObjectId} {access : SharedAccess}
local notation "dispatch" => ecmaDispatch caller opts

theorem preserve {obj : ObjectId} {c : Cell} (ins : Abstract r h)
    (fresh : h.objects obj = none) (empty : ∀ k, c.base.own k = none) :
    Abstract r (h.set obj c) := by
  have props (o : ObjectId) (k : Key) : own (h.set obj c) o k = own h o k := by
    unfold own
    by_cases ne : o = obj
    · subst o; rw [Heap.get_set,fresh]; exact empty k
    · rw [Heap.get_other _ _ _ _ ne]
  have member : ∀ {o k label arity code}, Member r h o k label arity code →
      Member r (h.set obj c) o k label arity code := by
    rintro o k label arity code ⟨f,prop,entry⟩
    exact ⟨f,(props _ _).trans prop,entry.after (Heap.get_other _ _ _ _ (entry.fresh_ne fresh))⟩
  refine ⟨ins.ctor.after (Heap.get_other _ _ _ _ (ins.ctor.fresh_ne fresh)),
    (props _ _).trans ins.absent,?_,(props _ _).trans ins.forward,(props _ _).trans ins.backward,
    ?_,fun row mem => member (ins.staticMethods row mem),member ins.species,
    fun row mem => member (ins.methods row mem),member ins.sort,member ins.sorted,member ins.tag,
    ?_,(props _ _).trans (ins.iterator.trans (props _ _).symm),
    (props _ _).trans (ins.string.trans (props _ _).symm)⟩
  · intro k w en conf
    rw [props]
    exact ins.hidden k w en conf
  · obtain ⟨p,found,rest⟩ := ins.ordinary
    have ne : r.typedArrayProto ≠ obj := by
      intro eq; rw [eq,fresh] at found; contradiction
    exact ⟨p,(Heap.get_other _ _ _ _ ne).trans found,rest⟩
  · intro row mem
    obtain ⟨name,label,m⟩ := ins.getters row mem
    exact ⟨name,label,member m⟩

def initial (r : Realm) (h : Heap) (a b : ObjectId) :=
  (h.set b (cell r 2 [])).set a (view r b)

/-- Construct the test fixture from arbitrary installed intrinsics and
three fresh addresses. The bound callback is allocated by the engine.
The receiver and buffer are the specified slot layouts for an initialized
fixed Uint8Array and a resizable, zero-filled two-byte ArrayBuffer. -/
theorem stage (ins : Abstract r h) (buf : BufferConstructors.Record r h false access)
    (af : h.objects a = none) (bf : h.objects b = none) (cf : h.objects cb = none)
    (ab : a ≠ b) (ca : cb ≠ a) (cbn : cb ≠ b) :
    let input := initial r h a b
    ∃ fn, let start := input.set cb (callback r fn b)
          Runs dispatch input (boundFunctionCreate fn (.object b) [.number (Number.ofInt 0)])
            start (.ok cb) ∧ Abstract r start ∧ Scene r start a b fn cb 2 [] := by
  intro input
  obtain ⟨fn,label,_,eq,method⟩ := buf.methods (lit "resize",some 1,.resize) (by decide +kernel)
  have nm : label = lit "resize" := Subtype.ext eq
  subst label
  have stored : (h.set b (cell r 2 [])).objects a = none :=
    (Heap.get_other _ _ _ _ ab).trans af
  have unused : input.objects cb = none :=
    (Heap.get_other _ _ _ _ ca).trans ((Heap.get_other _ _ _ _ cbn).trans cf)
  have method' : WeakConstructors.Entry r input fn (.arrayBuffer .resize) (lit "resize") 1 false :=
    method.after ((Heap.get_other _ _ _ _ (method.fresh_ne af)).trans
      (Heap.get_other _ _ _ _ (method.fresh_ne bf)))
  have back : input.objects b = some (cell r 2 []) :=
    (Heap.get_other _ _ _ _ ab.symm).trans (Heap.get_set ..)
  obtain ⟨creation,s⟩ := prepareWith (caller := caller) (opts := opts) method' (a := a)
    (Heap.get_set ..) back unused
  have kept : Abstract r input :=
    preserve (preserve ins bf (fun _ => rfl)) stored (fun _ => rfl)
  exact ⟨fn,creation,preserve kept unused (fun _ => rfl),s⟩

end Ecma262.Runtime.TypedFolds.Resize
