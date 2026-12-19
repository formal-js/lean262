import Ecma262.Runtime.ErrorAudit
import Checks.Constructors

namespace Checks.ErrorAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ErrorAudit
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages Checks.RealmLayout
open WeakConstructors (enter)
open ArrayFolds.Sparse (Pop)
open ArrayFrom.Closing (Identity)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h : Heap} {cb q parent o id err : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- On the completed realm the prototypes have names but no ErrorData
slot. Both checks perform public property lookup on the real built-ins. -/
theorem startup (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      ∀ k, TemplateAudit.Exact dispatch b.heap
        (publicCall r .isError .undefined [.object (r.errorProto k)]) b.heap (.boolean false) ∧
        Runs dispatch b.heap (publicCall r .display (.object (r.errorProto k)) [])
          b.heap (.ok (.string k.name)) := by
  intro r
  obtain ⟨a,b,start,ins⟩ := Constructors.errors p
  refine ⟨a,b,start,fun k => ?_⟩
  have props := ins.family k
  obtain ⟨c,seen,_,_,_,_,slot⟩ := props.ordinary
  constructor
  · rw [← slot]
    exact is_object ins seen _ []
  · obtain ⟨fn,link⟩ := ins.methods .display
    have same : Installed r (enter b.heap r fn) := ins.frame (fun _ _ ok => ok)
    have body : ReferenceRecords.run dispatch (errorString r (.object (r.errorProto k)))
        (enter b.heap r fn) (enter b.heap r fn) (.ok (.string k.name)) :=
      (same.family k).prototype_string (RegExpInstances.ecma _ _ _ _)
    rw [ErrorFamilies.run_string] at body
    rw [public_iff ins link]
    exact ⟨_,body,rfl⟩

/-- The first result is the prefix, and the second is the suffix. -/
theorem order (ins : Installed r h) (array : Flatten.Installed r h) (fresh : h.objects o = none) :
    ∃ getter z,
      let c := Mutation.receiver getter (lit "outer") (lit "inner")
      Runs dispatch (h.set o c) (publicCall r .display (.object o) [])
        z (.ok (.string (lit "outer: inner"))) ∧
      StandardObjects.own z o lengthKey = some (ArrayInstances.lengthProp 0 true) := by
  obtain ⟨getter,pop⟩ := ArrayFolds.Sparse.pop_entry array
  let c := Mutation.receiver getter (lit "outer") (lit "inner")
  obtain ⟨z,done,obj,_,len,_⟩ := Mutation.display (initial := initial) (opts := opts)
    (host := host) (policy := policy) (args := []) (s := lit "outer: inner")
    (ins.fresh fresh c) (pop.after (Heap.get_other _ _ _ _ (pop.fresh_ne fresh)))
    (Heap.get_set ..) rfl
  exact ⟨_,z,done,by rw [StandardObjects.own,obj]; exact len⟩

theorem inherited_undefined (ins : Installed r h) (pop : Pop r h cb)
    (fresh : h.objects o = none) (found : h.objects q = some (Mutation.options parent .undefined))
    (proto : h.objects parent = some (Mutation.getterBase cb)) :
    ∃ z, Runs dispatch h (construct (r.errorConstructor (.native .rangeError))
      [.string JSString.empty,.object q]) z (.ok o) ∧
      StandardObjects.own z o (key "cause") =
        some (StandardObjects.Attributes.data {} .undefined) ∧
      StandardObjects.own z q (key "0") = none := by
  obtain ⟨z,done,obj,consumed,_,_,cause,_⟩ := Mutation.native_cause (initial := initial)
    (opts := opts) (host := host) (policy := policy) (k := .native .rangeError)
    ins fresh (by decide) found proto pop JSString.empty []
  exact ⟨z,done,by rw [StandardObjects.own,obj]; exact cause,
    by rw [StandardObjects.own,consumed]; rfl⟩

/-- The marker survives even when the partial list is nonempty. -/
theorem abrupt (ins : Installed r h) (ident : Identity r h id) (pop : Pop r h cb)
    (found : h.objects q = some (Visit.source r q id cb (.string (lit "first"))))
    (fresh : h.objects o = none) (free : h.objects err = none) (diff : err ≠ o) :
    ∃ z, Runs dispatch h (construct (r.errorConstructor .aggregate) [.object q]) z
      (.error (.thrown (.object err))) ∧
      StandardObjects.own z q (key "0") = some (DestructuringAudit.Fresh.data (.boolean true)) ∧
      StandardObjects.own z o (key "errors") = none := by
  obtain ⟨_,run,_,_,_,_,kept,missing,_⟩ := Visit.invalid_result (initial := initial)
    (opts := opts) (host := host) (policy := policy) ins ident pop found fresh free diff
  exact ⟨_,run,kept,missing⟩

theorem bad_message (ins : Installed r h) (fresh : h.objects o = none)
    (free : h.objects err = none) (diff : err ≠ o) (source options : Value) (sym : SymbolId) :
    let a := h.set o (errorCell (r.errorProto .aggregate))
    Runs dispatch h (construct (r.errorConstructor .aggregate) [source,.symbol sym,options])
      (a.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  intro a
  apply (Aggregate.failure_iff ins).mpr
  let m := newborn h r .aggregate o
  have vacant : m.objects err = none := (Heap.get_other _ _ _ _ diff).trans free
  exact ⟨o,m,m.set err (errorCell (r.errorProto (.native .typeError))),.fault .typeError,
    fresh,.inl (.inr ⟨.fault .typeError,⟨rfl,rfl⟩,rfl⟩),⟨err,vacant,rfl,rfl⟩,rfl⟩

end Checks.ErrorAudit
