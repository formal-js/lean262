module

public import Ecma262.Runtime.IteratorConstructors.Dispatch

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o fn err : ObjectId} {m : Method}
  {recv v : Value} {args : List Value} {c : Cell} {δ : Dispatch}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The fifteen string-named Iterator.prototype methods require an object.
They do not require the internal brand of a generator or helper. -/
def transforms : Code → Bool
  | .eager .every | .eager .find | .eager .forEach | .eager .includes
  | .eager .join | .eager .reduce | .eager .some | .eager .toArray => true
  | .lazy .concat => false
  | .lazy _ => true
  | _ => false

theorem catalog_transforms (m : Method) (member : m ∈ catalog r) :
    transforms m.code = true ↔ m.site = .iterator ∧ ∃ name, m.prop = .str name := by
  simp only [catalog,List.mem_cons,List.not_mem_nil,or_false] at member
  repeat' rcases member with rfl|member
  try subst m
  all_goals simp [transforms,named]

theorem primitive (op : Code) (test : transforms op = true)
    (bad : recv.kind ≠ .object) (args : List Value) :
    op.program r recv args = .raise .typeError := by
  cases op <;> first | contradiction | skip
  case eager op =>
    cases op <;> first | contradiction | skip
    all_goals cases recv <;> first | rfl | exact False.elim (bad rfl)
  case lazy op =>
    cases op <;> first | contradiction | skip
    all_goals cases recv <;> first | rfl | exact False.elim (bad rfl)

theorem Linked.reject (link : Linked r h m fn) (fresh : h.objects err = none)
    (inner : Runs dispatch (enter h r fn) (m.code.program r recv args) (enter h r fn)
      (.error (.fault .typeError))) :
    Runs dispatch h (call (.object fn) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  link.call_iff.mpr (withContext_restores _ h ((enter h r fn).set err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _ (inner.expose_fault r fresh))

theorem Linked.reject_primitive (link : Linked r h m fn) (member : m ∈ catalog r)
    (iter : m.site = .iterator) (named : ∃ name, m.prop = .str name)
    (bad : recv.kind ≠ .object) (fresh : h.objects err = none) (args : List Value) :
    Runs dispatch h (call (.object fn) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply link.reject fresh
  rw [primitive _ ((catalog_transforms _ member).mpr ⟨iter,named⟩) bad]
  exact .done

theorem Linked.reject_helper (link : Linked r h m fn)
    (code : m.code = .helperNext ∨ m.code = .helperReturn)
    (live : h.objects o = some c) (wrong : c.helper = none)
    (fresh : h.objects err = none) (args : List Value) :
    Runs dispatch h (call (.object fn) (.object o) args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply link.reject fresh
  have found : (enter h r fn).objects o = some c := live
  rcases code with eq | eq <;> rw [eq] <;> refine .step (.read found) ?_ <;>
    simp only [Program.bind,wrong] <;> exact .done

theorem Linked.reject_wrapper (link : Linked r h m fn)
    (code : m.code = .eager .wrapNext ∨ m.code = .eager .wrapReturn)
    (live : h.objects o = some c) (wrong : c.wrappedIterator = none)
    (fresh : h.objects err = none) (args : List Value) :
    Runs dispatch h (call (.object fn) (.object o) args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply link.reject fresh
  have found : (enter h r fn).objects o = some c := live
  rcases code with eq | eq <;> rw [eq] <;> refine .step (.read found) ?_ <;>
    simp only [Program.bind,wrong] <;> exact .done

theorem no_helper_constructor (r : Realm) (access : SharedAccess) :
    lit "IteratorHelper" ∉ (globalConstructors r access).map Prod.fst ∧
    lit "WrapForValidIterator" ∉ (globalConstructors r access).map Prod.fst := by
  let name := fun i : Intrinsic => lit i.name (by cases i <;> decide)
  have only : ∀ x ∈ (globalConstructors r access).map Prod.fst, x ∈ Intrinsic.constructors.map name := by
    rw [globalConstructors,List.map_map]
    change ∀ x ∈ access.bindings.map name, _
    intro x mem
    unfold SharedAccess.bindings at mem
    split at mem
    · exact mem
    · obtain ⟨i,atEntry,eq⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨i,(List.mem_filter.mp atEntry).1,eq⟩
  exact ⟨fun mem => (by unfold name;decide : lit "IteratorHelper" ∉ Intrinsic.constructors.map name)
    (only _ mem),fun mem => (by unfold name;decide :
    lit "WrapForValidIterator" ∉ Intrinsic.constructors.map name) (only _ mem)⟩

end Ecma262.Runtime.IteratorConstructors
