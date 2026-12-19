module

public import Ecma262.Runtime.IteratorPublic
public import Ecma262.Runtime.ZipAudit.Finish

@[expose] public section

namespace Ecma262.Runtime.IteratorPublic
open IteratorConstructors ZipAudit ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {policy : Option Sort.Policy} {host : Host} {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def zipped (δ : Dispatch) (r : Realm) (keyed : Bool) (args : List Value) : Effect Value :=
  fun h f out =>
    (∃ mid state obj, Runs δ h (prepare r keyed (argument args 0) (argument args 1)) mid (.ok state) ∧
      Valid state ∧ state.keys.isSome = keyed ∧ none ∉ state.slots ∧
      mid.objects obj = none ∧ f = mid.set obj (created r mid state) ∧
      out = .ok (.object obj)) ∨
    (∃ err, Runs δ h (prepare r keyed (argument args 0) (argument args 1)) f (.error err) ∧
      out = .error err)

def zipMethod (keyed : Bool) : IteratorConstructors.Method :=
  named .constructor (if keyed then lit "zipKeyed" else lit "zip") 1 (.zip keyed)

theorem zip_public (ins : Installed r h) (keyed : Bool) :
    let method := zipMethod keyed
    ∃ fn, Linked r h method fn ∧ ∀ recv args f out,
      (Runs dispatch h (publicCall r.iteratorConstructor method.prop recv args) f out ↔
        ArrayPublic.observe r fn (zipped dispatch r keyed args) h f out) := by
  intro method
  obtain ⟨fn,link⟩ := ins.methods method (by cases keyed <;> simp [method,zipMethod,catalog])
  refine ⟨fn,link,fun recv args _ _ => observed ins link .here ?_⟩
  funext start finish outcome
  exact propext (start_iff keyed (argument args 0) (argument args 1))

end Ecma262.Runtime.IteratorPublic
