module

public import Ecma262.Runtime.TypedConstructorsElements
public import Ecma262.Runtime.TypedConstructorsBuffer

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer CollectionKeys WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def FromTyped (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (src : ObjectId) (h f : Heap) :=
  ∃ m w last b cell, Runs δ h (validateTypedArrayBounds src .sc) m (.ok w) ∧
    Copied δ r a w m last b ∧ last.objects a.obj = some cell ∧
    f = last.set a.obj (cell.attachView (fixedTypedArray b a.element 0 w.length))

def Initialize (δ : Dispatch) (r : Realm) (a : PendingTypedArray) (src : ObjectId)
    (rest : List Value) (h f : Heap) :=
  ∃ c, h.objects src = some c ∧
    if c.typedArray.isSome then FromTyped δ r a src h f
    else if c.buffer.isSome then FromBuffer δ r a src (argument rest 0) (argument rest 1) h f
    else Elements δ r a src h f

def Begin (δ : Dispatch) (r : Realm) (e : Element) (nt o : ObjectId) (h f : Heap)
    (withoutLength : Bool := false) :=
  ∃ base proto, Runs δ h (getPrototypeFromConstructor r nt (fun owner => owner.typedProto e))
    base (.ok proto) ∧ base.objects o = none ∧ f = base.set o (pending proto e withoutLength)

/-- NewTarget selects the prototype. The first argument determines
whether length conversion precedes allocation, or an already allocated
pending view is initialized from another object. -/
def Created (δ : Dispatch) (r : Realm) (e : Element) (nt : ObjectId) (args : List Value)
    (h f : Heap) (o : ObjectId) : Prop :=
  match args with
  | [] => ∃ m, Begin δ r e nt o h m ∧ Backed δ r ⟨o,e⟩ 0 m f
  | .object src :: rest =>
    ∃ m, Begin δ r e nt o h m true ∧ Initialize δ r ⟨o,e⟩ src rest m f
  | first :: _ =>
    ∃ after n m, Runs δ h (interpret (toIndex r.options first)) after (.ok n) ∧
      Begin δ r e nt o after m ∧ Backed δ r ⟨o,e⟩ n m f

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {o nt src : ObjectId}
    {e : Element} {n : Nat} {args rest : List Value}

theorem allocation_iff :
    Runs δ h (allocateTypedArray r e nt n) f (.ok o) ↔
    ∃ m, Begin δ r e nt o h m ∧ Backed δ r ⟨o,e⟩ n m f := by
  unfold allocateTypedArray
  constructor
  · intro run
    obtain ⟨_,⟨_,t⟩,made,tail⟩ := normal run
    obtain ⟨_,_,get,unused,el,eq⟩ := begin_iff.mp made
    change t = e at el
    subst t
    obtain ⟨_,⟨⟩,buffer,endStep⟩ := normal tail
    cases endStep
    exact ⟨_,⟨_,_,get,unused,eq⟩,backed_iff.mp buffer⟩
  · rintro ⟨_,⟨_,_,get,unused,eq⟩,buffer⟩
    exact Runs.bind_normal (begin_iff (a := ⟨o,e⟩) (withoutLength := false) |>.mpr ⟨_,_,get,unused,rfl,eq⟩)
      (Runs.bind_normal (backed_iff.mpr buffer) .done)

private def prepareView (r : Realm) (a : PendingTypedArray) (src : ObjectId)
    (rest : List Value) (c : Cell) : Program Unit :=
  if c.typedArray.isSome then initializeTypedArrayFromTypedArray r a src
  else if c.buffer.isSome then initializeTypedArrayFromArrayBuffer r a src (argument rest 0)
    (argument rest 1)
  else initializeTypedArrayFromElements r a src

private theorem object_code (r : Realm) (e : Element) (src nt : ObjectId) (rest : List Value) :
    typedArrayConstructor r (some e) (some nt) (.object src :: rest) = (do
      let a ← beginTypedArray r e nt true
      let c ← read src
      prepareView r a src rest c
      return a.obj) := by
  simp only [typedArrayConstructor,prepareView,Bind.bind]
  apply congrArg (Program.bind (beginTypedArray r e nt true))
  funext a
  apply congrArg (Program.bind (read src))
  funext c
  split
  · rfl
  · split <;> rfl

theorem object_iff :
    Runs δ h (typedArrayConstructor r (some e) (some nt) (.object src :: rest)) f (.ok o) ↔
      ∃ m, Begin δ r e nt o h m true ∧ Initialize δ r ⟨o,e⟩ src rest m f := by
  rw [object_code]
  constructor
  · intro run
    obtain ⟨_,⟨_,t⟩,made,tail⟩ := normal run
    obtain ⟨_,_,get,unused,el,eq⟩ := begin_iff.mp made
    change t = e at el
    subst t
    obtain ⟨_,c,seen,more⟩ := normal tail
    obtain ⟨_,live,rfl,cell⟩ := EnvironmentRecords.issued seen
    cases cell
    obtain ⟨_,⟨⟩,init,last⟩ := normal more
    cases last
    refine ⟨_,⟨_,_,get,unused,eq⟩,_,live,?_⟩
    unfold prepareView at init
    split at init
    · rename_i yes
      rw [ite_eq_left yes]
      exact typed_source_iff.mp init
    · rename_i no
      rw [ite_eq_right no]
      split at init
      · rename_i yes
        rw [ite_eq_left yes]
        exact buffer_iff.mp init
      · rename_i no
        rw [ite_eq_right no]
        exact elements_iff.mp init
  · rintro ⟨middle,⟨_,_,get,unused,eq⟩,c,live,init⟩
    apply Runs.bind_normal ((begin_iff (a := ⟨o,e⟩) (withoutLength := true)).mpr ⟨_,_,get,unused,rfl,eq⟩)
    apply Runs.bind_normal (show Runs δ middle (read src) middle (.ok c) from .step (.read live) .done)
    apply Runs.bind_normal (h' := f) (a := ())
    · unfold prepareView
      split at init
      · rename_i yes
        rw [ite_eq_left yes]
        exact typed_source_iff.mpr init
      · rename_i no
        rw [ite_eq_right no]
        split at init
        · rename_i yes
          rw [ite_eq_left yes]
          exact buffer_iff.mpr init
        · rename_i no
          rw [ite_eq_right no]
          exact elements_iff.mpr init
    · exact .done

theorem creation :
    Runs δ h (typedArrayConstructor r (some e) (some nt) args) f (.ok o) ↔
      Created δ r e nt args h f o := by
  cases args with
  | nil => exact allocation_iff
  | cons v rest =>
    cases v
    case object => exact object_iff
    all_goals
      simp only [typedArrayConstructor,Created,Bind.bind,Conventions.question_iff,
        allocation_iff,reduceCtorEq,and_false,exists_false,or_false]
      constructor
      · rintro ⟨_,_,idx,_,init⟩; exact ⟨_,_,_,idx,init⟩
      · rintro ⟨_,_,_,idx,init⟩; exact ⟨_,_,idx,_,init⟩

theorem Record.creation_iff {initial : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {target : Option ObjectId} (typed : Record r h e) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (construct (r.typedConstructor e) args target) f (.ok o) ↔
    ∃ last, Created d r e (target.getD (r.typedConstructor e)) args
        (enter h r (r.typedConstructor e)) last o ∧ f = {last with contexts := h.contexts} := by
  intro d
  rw [typed.created_iff]
  simp only [creation,d]

end Ecma262.Runtime.TypedConstructors
