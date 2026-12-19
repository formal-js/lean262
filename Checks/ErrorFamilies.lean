import Ecma262.Runtime.ErrorFamilies
import Checks.RealmAudit

namespace Checks.ErrorFamilies
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ErrorFamilies
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmStages (registered populatedErrors execution free_after_errors)
open Checks.RealmLayout (empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

theorem names : errorKinds.map ErrorKind.name =
    [lit "Error",lit "EvalError",lit "RangeError",lit "ReferenceError",lit "SyntaxError",
      lit "TypeError",lit "URIError",lit "AggregateError",lit "SuppressedError"] := rfl

theorem arities : errorKinds.map ErrorKind.arity = [1,1,1,1,1,1,1,2,3] := rfl

theorem global_names (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      ∀ k, Resolved r a.heap b.heap k := by
  obtain ⟨a,b,ran,post⟩ := Checks.RealmAudit.postcondition p
  exact ⟨a,b,ran,Ecma262.Runtime.ErrorFamilies.resolve post⟩

theorem all_families (p : Policies) (base : Nat) :
    let r := realm p base
    let h := populatedErrors r base
    Runs (stageDispatch r) empty (RealmStages.stage r) h (.ok ()) ∧
    ∀ k, Certified r h k (firstFree base) :=
  ⟨execution p base,certified p base (registered _) _ (by unfold firstFree; omega)⟩

theorem direct_error (p : Policies) (base : Nat) (caller : Realm) (receiver : Value) :
    let r := realm p base
    let h := populatedErrors r base
    let o : ObjectId := ⟨firstFree base + 2⟩
    let after := h.set o (errorCell (r.errorProto .base))
    Runs (ecmaDispatch caller) h (call (.object (r.errorConstructor .base)) receiver)
      after (.ok (.object o)) ∧
    Runs (ecmaDispatch caller) after (isError (.object o)) after (.ok true) ∧
    Runs (ecmaDispatch caller) after (errorString r (.object o)) after (.ok (.string (lit "Error"))) := by
  intro r h o after
  exact ((all_families p base).2 .base).cells.empty_call
    ((free_after_errors p base).1 o (Nat.le_refl _)) (by decide) receiver

variable {r caller owner : Realm} {o target proto : ObjectId} {h f mid : Heap}
    {k : ErrorKind} {δ : Dispatch}

theorem inherited_from_target (live : Properties r h .base)
    (lookup : Runs (ecmaDispatch caller) (entered r (r.errorConstructor .base) h)
      (get target (key "prototype")) mid (.ok (.object proto)))
    (fresh : mid.objects o = none) :
    Runs (ecmaDispatch caller) h (construct (r.errorConstructor .base) [] (some target))
      {(mid.set o (errorCell proto)) with contexts := h.contexts} (.ok o) :=
  live.code.derived lookup fresh (by rw [no_fields (by decide)]; exact ⟨rfl,rfl⟩)

theorem cross_realm {cell : Cell} (live : Properties r h (.native .typeError))
    (lookup : Runs (ecmaDispatch caller) (entered r (r.errorConstructor (.native .typeError)) h)
      (get target (key "prototype")) mid (.ok .null))
    (found : mid.objects target = some cell) (home : cell.realm = some owner)
    (fresh : mid.objects o = none) :
    Runs (ecmaDispatch caller) h (construct (r.errorConstructor (.native .typeError)) [] (some target))
      {(mid.set o (errorCell (owner.errorProto (.native .typeError)))) with contexts := h.contexts}
      (.ok o) :=
  live.code.foreign lookup (by simp) found home fresh
    (by rw [no_fields (by decide)]; exact ⟨rfl,rfl⟩)

theorem suppress_both (live : Properties r h .suppressed) (fresh : h.objects o = none)
    (a b extra recv : Value) :
    let fn := r.errorConstructor .suppressed
    let p := r.errorProto .suppressed
    let object := (entered r fn h).set o (errorCell p)
    let after := suppressedHeap object o p a b
    Runs (ecmaDispatch caller) h (call (.object fn) recv [a,b,.undefined,extra])
      {after with contexts := h.contexts} (.ok (.object o)) ∧
    after.objects o = some (suppressedCell p a b) := by
  intro fn p object after
  have init := suppressed (r := r) (args := [a,b,.undefined,extra])
    (RegExpInstances.ecma caller {} {} none)
    (Heap.get_set (entered r fn h) o (errorCell p)) rfl
  exact ⟨(live.code.call_construct _ _).mpr (Runs.bind_normal (live.make fresh init.1) .done),
    init.2.1⟩

theorem aggregate_no_source (live : Properties r h .aggregate) (fresh : h.objects o = none) :
    let fn := r.errorConstructor .aggregate
    let inside := entered r fn h
    Runs (ecmaDispatch caller) inside (errorConstructor r fn none .aggregate [])
      (inside.set o (errorCell (r.errorProto .aggregate))) (.error (.fault .typeError)) := by
  intro fn inside
  apply failed.mpr
  refine .inr ⟨inside,_,o,live.selected,fresh,?_⟩
  change ReferenceRecords.followed (ReferenceRecords.success ()) (fun _ =>
    ReferenceRecords.followed (ReferenceRecords.success ()) (fun _ =>
      errors _ _ _ .undefined)) _ _ _
  simp only [ReferenceRecords.followed_success,Ecma262.Runtime.ErrorFamilies.errors,ArgumentAudit.sync,
    ArgumentAudit.syncMethod,ReferenceRecords.objectFor,ReferenceRecords.followed_failure]
  exact ⟨rfl,rfl⟩

theorem aggregate_cause_first (live : Properties r h .aggregate) (fresh : h.objects o = none)
    (source : Value) (options : ObjectId) {err : Abrupt}
    (failedHas : ReferenceRecords.method (ecmaDispatch caller) options (.has (key "cause"))
      ((entered r (r.errorConstructor .aggregate) h).set o (errorCell (r.errorProto .aggregate)))
      f (.error err)) :
    let fn := r.errorConstructor .aggregate
    Runs (ecmaDispatch caller) (entered r fn h)
      (errorConstructor r fn none .aggregate [source,.undefined,.object options]) f (.error err) := by
  intro fn
  exact failed.mpr (.inr ⟨_,_,o,live.selected,fresh,
    .inl ⟨_,(),⟨rfl,rfl⟩,.inr ⟨_,.inr ⟨_,failedHas,rfl⟩,rfl⟩⟩⟩)

end Checks.ErrorFamilies
