module

public import Ecma262.Runtime.ViewValues.Resize

@[expose] public section

namespace Ecma262.Runtime.ViewValues
open ReferenceRecords
open OperatorsAudit (coercion)
open WeakConstructors (enter)
open ViewConstructors (Installed Intact filled)

variable {r initial : Realm} {δ : Dispatch} {h base mid final : Heap} {o fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {args : List Value} {k : ViewElement} {wr : Bool} {v : DataViewSlots}
    {c : Cell} {j : Nat} {err : Abrupt} {e : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem index_error (live : h.objects o = some c) (slot : c.dataView = some v)
    (failed : coercion δ (toIndex r.options (argument args 0)) h final (.error err)) :
    Runs δ h (dataViewMethod r (scalar wr k) (.object o) args) final (.error err) :=
  (scalar_iff live slot).mpr (.inl ⟨_,failed,rfl⟩)

theorem value_error (live : h.objects o = some c) (slot : c.dataView = some v)
    (index : coercion δ (toIndex r.options (argument args 0)) h mid (.ok j))
    (failed : convert δ r k (argument args 1) mid final (.error err)) :
    Runs δ h (dataViewMethod r (.set k) (.object o) args) final (.error err) :=
  (scalar_iff (wr := true) (k := k) live slot).mpr
    (.inr ⟨_,_,index,.inl ⟨_,.inr ⟨_,failed,rfl⟩,rfl⟩⟩)

/-- A user throw from either conversion is already a language value.
The outer operation preserves the exact thrown value and the heap as
left by the conversion, restoring only the caller's contexts. -/
theorem public_throw (ins : Installed r base) (frame : Intact r base h)
    (live : h.objects o = some (filled r.dataViewProto v))
    (failed : ∀ id, Link r h (scalar wr k) id →
      (coercion dispatch (toIndex r.options (argument args 0))
        (enter h r id) final (.error (.thrown e))) ∨
      (wr = true ∧ ∃ mid j, coercion dispatch (toIndex r.options (argument args 0))
        (enter h r id) mid (.ok j) ∧
        convert dispatch r k (argument args 1) mid final (.error (.thrown e)))) :
    Runs dispatch h (access o (scalar wr k) (.object o) args)
      {final with contexts := h.contexts} (.error (.thrown e)) := by
  obtain ⟨id,link,observe⟩ := inherited (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins frame live (scalar wr k)
  apply (observe _ _ _).mpr
  refine ⟨final,final,.thrown e,?_,⟨rfl,rfl⟩,rfl⟩
  rw [← run_method]
  rcases failed id link with index|⟨rfl,mid,j,index,fail⟩
  · exact index_error live rfl index
  · exact value_error live rfl index fail

end Ecma262.Runtime.ViewValues
