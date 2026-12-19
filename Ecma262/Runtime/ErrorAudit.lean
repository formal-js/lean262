module

public import Ecma262.Runtime.ErrorAudit.Fields
public import Ecma262.Runtime.ErrorAudit.Visit

@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy


theorem Installed.frame (ins : Installed r h)
    (keep : ∀ x d, h.objects x = some d → final.objects x = some d) :
    Installed r final := by
  have own {x : ObjectId} {k : Key} {p : Property}
      (desc : StandardObjects.own h x k = some p) : StandardObjects.own final x k = some p := by
    cases found : h.objects x with
    | none => simp [StandardObjects.own,found] at desc
    | some d =>
      simp only [StandardObjects.own,keep x d found,found] at desc ⊢
      exact desc
  refine ⟨fun k => ?_,fun k => own (ins.global k),fun op => ?_⟩
  · have info := ins.family k
    obtain ⟨_,seen,code⟩ := info.function
    obtain ⟨_,obj,base⟩ := info.ordinary
    exact ⟨own info.name,own info.arity,own info.link,own info.back,own info.empty,
      own info.label,⟨_,keep _ _ seen,code⟩,⟨_,keep _ _ obj,base⟩⟩
  · obtain ⟨id,prop,entry⟩ := ins.methods op
    obtain ⟨_,found,_⟩ := entry.live
    exact ⟨id,own prop,entry.after ((keep _ _ found).trans found.symm)⟩

theorem Installed.fresh (ins : Installed r h) (vacant : h.objects o = none) (c : Cell) :
    Installed r (h.set o c) := by
  apply ins.frame
  intro x d live
  have ne : x ≠ o := by rintro rfl; rw [live] at vacant; cases vacant
  exact (Heap.get_other _ _ _ _ ne).trans live

/-- The calling realm and the constructor realm need not be the same.
Error.isError still recognizes the actual newly allocated native error. -/
theorem other_realm {owner : Realm} (here : Installed r h) (there : Installed owner h)
    (fresh : h.objects o = none) (simple : k ≠ .aggregate ∧ k ≠ .suppressed) (recv : Value) :
    let z := h.set o (errorCell (owner.errorProto k))
    Runs dispatch h (construct (owner.errorConstructor k)) z (.ok o) ∧
    TemplateAudit.Exact dispatch z (publicCall r .isError recv [.object o]) z (.boolean true) :=
  ⟨(there.family k).empty_new fresh simple,
    is_object (here.fresh fresh _) (Heap.get_set ..) recv []⟩

end Ecma262.Runtime.ErrorAudit
