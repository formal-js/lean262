import Ecma262.Runtime.ObjectIntegrity

namespace Checks.ObjectIntegrity
open Ecma262 Ecma262.Runtime
open ObjectIntegrity ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {r initial : Realm} {h a b m q z : Heap} {o g s : ObjectId} {δ : Dispatch}
  {k j t : Key} {e : Abrupt} {v : Value} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An omitted argument stays undefined, with no object wrapper. -/
example (ins : ObjectPublic.Installed r h) :
    TemplateAudit.Exact dispatch h (ObjectPublic.publicCall r (.ctor .freeze) .null []) h .undefined :=
  public_primitive ins (.restrict .frozen) .null [] (by nofun)

example (ins : ObjectPublic.Installed r h) :
    TemplateAudit.Exact dispatch h
      (ObjectPublic.publicCall r (.ctor .isSealed) .null [.number .nan]) h (.boolean true) :=
  public_primitive ins (.test .sealed) .null [_] (by nofun)

/-- Enumeration and setter identity survive freezing. A data value
remains writable when sealed and becomes read-only when frozen. -/
example :
    protect .frozen ⟨.accessor (some g) (some s),false,true⟩ =
      ⟨.accessor (some g) (some s),false,false⟩ ∧
    protect .sealed ⟨.data v true,true,true⟩ = ⟨.data v true,true,false⟩ ∧
    protect .frozen ⟨.data v true,true,true⟩ = ⟨.data v false,true,false⟩ :=
  ⟨rfl,rfl,rfl⟩

example (A : Ordinary) (present : A.own (.sym sym) = some ⟨.data v true,false,true⟩) :
    satisfies .sealed (result .sealed A) = true ∧
    satisfies .frozen (result .sealed A) = false ∧
    (result .frozen A).own (.sym sym) = some ⟨.data v false,false,false⟩ := by
  refine ⟨satisfies_result ..,?_,by rw [result_own,present]; rfl⟩
  rw [← Bool.not_eq_true]
  intro yes
  have live : (result .sealed A).own (.sym sym) = some ⟨.data v true,false,false⟩ := by
    rw [result_own,present]; rfl
  have bad := (satisfies_iff.mp yes).2 _ _ live
  contradiction

/-- A proxy can refuse a later definition. The first write, the
PreventExtensions effect and even the refusing trap's effects survive.
No OwnProperty read or third definition is needed for seal. -/
example (stop : method δ o .prevent h a (.ok true))
    (keys : method δ o .ownKeys a b (.ok [k,j,t]))
    (first : method δ o (.defineOwn k lock) b m (.ok true))
    (second : method δ o (.defineOwn j lock) m z (.ok false)) :
    Runs δ h (ObjectFn.restrict .sealed (.object o)) z (.error (.fault .typeError)) := by
  apply restrict_error.mpr
  exact .inl (.inr ⟨_,stop,.inr ⟨_,_,keys,[k],j,[t],m,rfl,
    .cons (adjusted.mpr (ArrayMoves.update_ok.mpr first)) .nil,
    sealed_error.mpr (.inr ⟨second,rfl⟩)⟩⟩)

/-- Freeze skips a missing first property, uses a generic descriptor
for the accessor, and preserves a later abrupt completion unchanged. -/
example (stop : method δ o .prevent h a (.ok true))
    (keys : method δ o .ownKeys a b (.ok [k,j,t]))
    (missing : method δ o (.own k) b m (.ok none))
    (read : method δ o (.own j) m q (.ok (some ⟨.accessor (some g) (some s),true,true⟩)))
    (write : method δ o (.defineOwn j lock) q q (.ok true))
    (last : method δ o (.own t) q z (.error e)) :
    Runs δ h (ObjectFn.restrict .frozen (.object o)) z (.error e) := by
  apply restrict_error.mpr
  refine .inl (.inr ⟨_,stop,.inr ⟨_,_,keys,[k,j],t,[],q,rfl,?_,frozen_error.mpr (.inl last)⟩⟩)
  exact .cons (adjusted.mpr (.inl ⟨_,_,missing,rfl,rfl⟩))
    (.cons (adjusted.mpr (.inl ⟨_,_,read,ArrayMoves.update_ok.mpr write⟩)) .nil)

example (ext : method δ o .extensible h z (.ok true)) (l : Level) :
    Runs δ h (testIntegrityLevel o l) z (.ok false) := by
  change run δ _ _ _ _
  rw [run_test,test_false]
  exact .inl ext

/-- A writable data property stops isFrozen immediately. -/
example (ext : method δ o .extensible h a (.ok false))
    (keys : method δ o .ownKeys a b (.ok [k,j]))
    (writable : method δ o (.own k) b z (.ok (some ⟨.data v true,true,false⟩))) :
    Runs δ h (testIntegrityLevel o .frozen) z (.ok false) := by
  change run δ _ _ _ _
  rw [run_test,test_false]
  exact .inr ⟨_,_,_,ext,keys,[],k,[j],b,rfl,.nil,inspected.mpr ⟨_,writable,rfl⟩⟩

/-- A one-element Uint8Array remains closed when Object.freeze throws. -/
example (ins : ObjectPublic.Installed r h)
    (data : TypedConstructors.Local h r .u8 o buf 1 [7]) (fresh : h.objects err = none) :
    Runs dispatch h (ObjectPublic.publicCall r (.ctor .freeze) .undefined [.object o])
      ((Views.after h o buf r .u8 1).set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) :=
  Views.public_failure ins data (by decide) .frozen fresh .undefined []

end Checks.ObjectIntegrity
