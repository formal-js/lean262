module

public import Ecma262.Runtime.TemplateAudit.Freeze

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ArrayInstances Invariants

variable {δ : Dispatch} {h : Heap} {obj raw : ObjectId} {c b : Cell}
  {k : Key} {i : Nat} {parts : List TemplatePart} {p : TemplatePart}
  {r : Realm} {project : TemplatePart → Value}

def cookedValue (p : TemplatePart) := (p.cooked.map Value.string).getD .undefined
def rawValue (p : TemplatePart) := Value.string p.raw

/-- Exact contents up to but excluding the current index. All higher
indices and all non-indexed properties other than length are absent. -/
structure Filling (r : Realm) (project : TemplatePart → Value) (parts : List TemplatePart)
    (i : Nat) (c : Cell) : Prop where
  ok : Locked c parts.length true
  proto : c.base.prototype = some r.arrayProto
  extensible : c.base.extensible = true
  index : ∀ k j, Ordinary.arrayIndex k = some j → c.base.own k =
    if j < i then parts[j]?.map (fun p => data (project p) true) else none
  other : ∀ k, k ≠ lengthKey → Ordinary.arrayIndex k = none → c.base.own k = none

theorem start (r : Realm) (project : TemplatePart → Value) (bound : parts.length < 2^32) :
    Filling r project parts 0 (initial r parts.length) := by
  obtain ⟨valid,proto,ext,_,len,fresh⟩ := initial_properties r none bound
  have shape := shape_at valid (x := true) (n := parts.length) ⟨bound,len⟩
  refine ⟨⟨valid,shape,?_⟩,proto,ext,?_,fun k ne _ => fresh k ne⟩
  · intro k p ne present
    rw [fresh _ ne] at present
    contradiction
  · intro k j idx; simpa using fresh k (not_length idx)

def add (c : Cell) (k : Key) (v : Value) : Cell := {c with base := c.base.put k (data v true)}

theorem filled_next (state : Filling r project parts i c) (idx : Ordinary.arrayIndex k = some i)
    (atIndex : parts[i]? = some p) : Filling r project parts (i+1) (add c k (project p)) := by
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  have shape := shape_put state.ok.shape (not_length idx)
    (fun _ h => (Option.some.inj (idx.symm.trans h)) ▸ lt) (data (project p) true)
  refine ⟨⟨replace state.ok.valid shape,shape,?_⟩,state.proto,state.extensible,?_,?_⟩
  · intro l q ne own
    by_cases eq : l = k
    · simp [add,Ordinary.put,eq] at own
      exact ⟨_,_,own.symm⟩
    · exact state.ok.fixed l q ne (by simpa [add,Ordinary.put,eq] using own)
  · intro l j index
    by_cases eq : j = i
    · subst j
      cases index_unique index idx
      simp [add,Ordinary.put,atIndex]
    · have diff : l ≠ k := by rintro rfl; rw [idx] at index; cases index; contradiction
      simp only [add,Ordinary.put,ite_eq_right diff,state.index l j index,
        show j < i+1 ↔ j < i by omega]
  · intro l ne other
    have diff : l ≠ k := by rintro rfl; rw [idx] at other; contradiction
    simp [add,Ordinary.put,diff,state.other l ne other]

theorem add_entry (arrays : Arrays δ) (found : h.objects obj = some c)
    (state : Filling r project parts i c) (idx : Ordinary.arrayIndex k = some i)
    (atIndex : parts[i]? = some p) :
    Exact δ h (definePropertyOrThrow obj k (templateDescriptor (project p) true))
      (h.set obj (add c k (project p))) () := by
  have small := (List.getElem?_eq_some_iff.mp atIndex).choose
  apply below arrays found state.ok.valid state.ok.shape idx small (p := data (project p) true)
  rw [state.extensible,state.index k i idx,ite_eq_right (Nat.lt_irrefl _)]
  rfl

def entries (obj raw : ObjectId) (i : Nat) (rest : List TemplatePart) : Program Unit := do
  for (part,j) in rest.zipIdx i do defineTemplateEntry obj raw j part

theorem entries_cons (obj raw : ObjectId) (i : Nat) (p : TemplatePart) (rest) :
    entries obj raw i (p :: rest) =
      Program.bind (defineTemplateEntry obj raw i p) (fun _ => entries obj raw (i+1) rest) := by
  simp only [entries,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

/-- The two indexed property definitions are made in lockstep. This is
an exact execution theorem for the actual loop at every starting index. -/
theorem fill (arrays : Arrays δ) (diff : raw ≠ obj)
    (found : h.objects obj = some c) (second : h.objects raw = some b)
    (cooked : Filling r cookedValue parts i c) (original : Filling r rawValue parts i b)
    (rest : List TemplatePart) (atRest : parts.drop i = rest) (bound : i ≤ parts.length) :
    ∃ next a d, Exact δ h (entries obj raw i rest) next () ∧ Frame obj raw h next ∧
      next.objects obj = some a ∧ next.objects raw = some d ∧
      Filling r cookedValue parts parts.length a ∧ Filling r rawValue parts parts.length d := by
  induction rest generalizing h c b i with
  | nil =>
    cases Nat.le_antisymm bound (List.drop_eq_nil_iff.mp atRest)
    exact ⟨h,c,b,.done _ _ _,.refl ..,found,second,cooked,original⟩
  | cons p rest ih =>
    have head : parts[i]? = some p := by rw [← List.head?_drop,atRest]; rfl
    have small := (List.getElem?_eq_some_iff.mp head).choose
    have size := cooked.ok.shape.bound
    obtain ⟨k,idx,key⟩ := key_at (i := i) δ h (by omega)
    let first := h.set obj (add c k (cookedValue p))
    let mid := first.set raw (add b k (rawValue p))
    have a := add_entry arrays found cooked idx head
    have b' : first.objects raw = some b := (Heap.get_other _ _ _ _ diff).trans second
    have d := add_entry arrays b' original idx head
    have one : Exact δ h (defineTemplateEntry obj raw i p) mid () := by
      unfold defineTemplateEntry
      apply Exact.bind key
      apply Exact.bind a
      exact d
    have current : mid.objects obj = some (add c k (cookedValue p)) :=
      (Heap.get_other _ _ _ _ diff.symm).trans (Heap.get_set ..)
    have tail : parts.drop (i+1) = rest := by rw [← List.drop_drop,atRest]; rfl
    obtain ⟨_,_,_,run,frame,live,live',ca,cb⟩ := ih current (Heap.get_set ..)
      (filled_next cooked idx head) (filled_next original idx head) tail small
    rw [entries_cons]
    exact ⟨_,_,_,one.bind run,(Frame.left _ _ _ _).trans ((Frame.right _ _ _ _).trans frame),
      live,live',ca,cb⟩

end Ecma262.Runtime.TemplateAudit
