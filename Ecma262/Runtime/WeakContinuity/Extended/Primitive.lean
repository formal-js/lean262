module

public import Ecma262.Runtime.WeakContinuity.Public

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity
open WeakConstructors WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

section
variable {δ : Dispatch} {h m f : Heap} {r initial : Realm}
    {fn o : ObjectId} {c : Cell} {v : Value} {s : Option Value}

/-- There is no runtime primitive for changing an existing WeakRef
target other than raw whole-cell write. For a branded object or a
borrowed deref function, admit ordinary object and private-element
updates. For other objects the payload may be entirely replaced. -/
inductive Edit (old : Cell) : Cell → Prop
  | properties (base : Ordinary) (elements : List (PrivateName × PrivateElement)) :
      Edit old {old with base,privateElements := elements}
  | registry (slots : FinalizationSlots) :
      Edit old {old with finalization := some slots}
  | other (unbranded : old.weakRefTarget = none)
      (different : old.flavor ≠ .builtin (.weak .deref)) (new : Cell) : Edit old new

/-- Commands without nested execution. In particular, a raw call to
the host cannot enter a proof as an opaque transition. -/
def Atomic (h : Heap) : {α : Type} → Command α → Prop
  | _, .makeJobCallback .. | _, .enterJobCallback .. | _, .leaveJobCallback ..
  | _, .driveGenerator .. | _, .resumeAsync .. | _, .resumeWait ..
  | _, .clearKept | _, .chooseCleared .. | _, .cleanupError ..
  | _, .debugAction | _, .ensureCompile .. | _, .directEval ..
  | _, .resizeBuffer .. | _, .growBuffer .. | _, .hostEnsure ..
  | _, .hostLoadImportedModule .. | _, .getImportMetaProperties ..
  | _, .finalizeImportMeta .. | _, .syntheticSteps .. | _, .invoke .. => False
  | _, .write obj new => ∃ old, h.objects obj = some old ∧ Edit old new
  | _, _ => True

structure Frame (h f : Heap) : Prop where
  slot : ∀ {o s}, Slot h o s → Slot f o s
  method : ∀ {r fn}, Method r h fn → Method r f fn

theorem Frame.trans (a : Frame h m) (b : Frame m f) : Frame h f :=
  ⟨fun x => b.slot (a.slot x),fun x => b.method (a.method x)⟩

theorem Frame.keep (all : ∀ {o c}, h.objects o = some c → f.objects o = some c) :
    Frame h f := by
  constructor
  · rintro _ _ ⟨c,found,slot⟩
    exact ⟨c,all found,slot⟩
  · rintro _ _ ⟨c,found,method⟩
    exact ⟨c,all found,method⟩

theorem Frame.fresh (free : h.objects o = none) : Frame h (h.set o c) := by
  apply Frame.keep
  intro j cell found
  rw [Heap.get_other _ _ _ _ (show j ≠ o by rintro rfl; rw [free] at found; contradiction)]
  exact found

theorem Frame.edit (found : h.objects o = some c) (update : Edit c d) :
    Frame h (h.set o d) := by
  constructor
  · rintro j s ⟨old,atObj,slot⟩
    by_cases eq : j = o
    · subst j; rw [found] at atObj; cases atObj
      refine ⟨_,Heap.get_set ..,?_⟩
      cases update with
      | properties | registry => exact slot
      | other off => rw [off] at slot; contradiction
    exact ⟨_,(Heap.get_other _ _ _ _ eq).trans atObj,slot⟩
  · rintro r j ⟨old,atObj,code⟩
    by_cases eq : j = o
    · subst j; rw [found] at atObj; cases atObj
      refine ⟨_,Heap.get_set ..,?_⟩
      cases update with
      | properties | registry => exact code
      | other _ off => exact False.elim (off code.2.1)
    exact ⟨_,(Heap.get_other _ _ _ _ eq).trans atObj,code⟩

theorem Frame.atomic {op : Command α} {res : Outcome α}
    (step : Executes δ h op f res) (permitted : Atomic h op) : Frame h f := by
  cases step <;> first
    | exact Frame.keep (fun found => found)
    | exact False.elim permitted
    | apply Frame.fresh; assumption
    | skip
  obtain ⟨c,found,edit⟩ := permitted
  exact Frame.edit found edit

end
end Ecma262.Runtime.WeakContinuity
