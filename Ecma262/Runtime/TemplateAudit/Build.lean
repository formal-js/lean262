module

public import Ecma262.Runtime.TemplateAudit.Entries

@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar ArrayInstances Invariants

variable {δ : Dispatch} {h : Heap} {obj raw : ObjectId} {c b : Cell}
  {k : Key} {parts : List TemplatePart} {r : Realm}

/-- Entire own-property domain of one frozen array. The sole additional
non-index property of the cooked array is its non-enumerable raw link. -/
structure Image (r : Realm) (parts : List TemplatePart) (project : TemplatePart → Value)
    (link : Option ObjectId) (c : Cell) : Prop where
  ok : Locked c parts.length false
  proto : c.base.prototype = some r.arrayProto
  nonextensible : c.base.extensible = false
  index : ∀ k i, Ordinary.arrayIndex k = some i →
    c.base.own k = parts[i]?.map (fun p => data (project p) true)
  other : ∀ k, k ≠ lengthKey → Ordinary.arrayIndex k = none →
    c.base.own k = if k = rawKey then link.map (fun o => data (.object o) false) else none

structure Built (r : Realm) (parts : List TemplatePart) (obj raw : ObjectId) (h : Heap) : Prop where
  distinct : raw ≠ obj
  cooked : ∃ c, h.objects obj = some c ∧ Image r parts cookedValue (some raw) c
  original : ∃ b, h.objects raw = some b ∧ Image r parts rawValue none b

def withRaw (c : Cell) (raw : ObjectId) : Cell :=
  {c with base := c.base.put rawKey (data (.object raw) false)}

theorem install_raw (arrays : Arrays δ) (found : h.objects obj = some c)
    (state : Filling r cookedValue parts parts.length c) (raw : ObjectId) :
    Exact δ h (definePropertyOrThrow obj rawKey (templateDescriptor (.object raw) false))
      (h.set obj (withRaw c raw)) () ∧ Locked (withRaw c raw) parts.length true := by
  have shape := shape_put state.ok.shape raw_not_length
    (fun _ eq => by rw [raw_not_index] at eq; contradiction) (data (.object raw) false)
  refine ⟨?_,replace state.ok.valid shape,shape,?_⟩
  · apply nonindex arrays found state.ok.valid raw_not_length raw_not_index
      (p := data (.object raw) false)
    rw [state.extensible,state.other _ raw_not_length raw_not_index]
    rfl
  · intro k p ne own
    by_cases eq : k = rawKey
    · simp [withRaw,Ordinary.put,eq] at own
      exact ⟨_,_,own.symm⟩
    · exact state.ok.fixed k p ne (by simpa [withRaw,Ordinary.put,eq] using own)

theorem completed (state : Filling r project parts parts.length c)
    (idx : Ordinary.arrayIndex k = some i) :
    c.base.own k = parts[i]?.map (fun p => data (project p) true) := by
  rw [state.index k _ idx]
  split
  · rfl
  next ge => rw [List.getElem?_eq_none (Nat.le_of_not_lt ge)]; rfl

theorem cooked_image (state : Filling r cookedValue parts parts.length c)
    (locked : Locked b parts.length false) (f : Freezing (withRaw c raw) b) :
    Image r parts cookedValue (some raw) b := by
  refine ⟨locked,f.proto.trans state.proto,f.nonextensible,?_,?_⟩
  · intro k i idx
    have ne : k ≠ rawKey := by rintro rfl; rw [raw_not_index] at idx; contradiction
    rw [f.same k (not_length idx)]
    simp only [withRaw,Ordinary.put,ite_eq_right ne,completed state idx]
  · intro k ne other
    rw [f.same k ne]
    simp only [withRaw,Ordinary.put,state.other _ ne other,Option.map_some]

theorem original_image (state : Filling r rawValue parts parts.length c)
    (locked : Locked b parts.length false) (f : Freezing c b) :
    Image r parts rawValue none b := by
  refine ⟨locked,f.proto.trans state.proto,f.nonextensible,?_,?_⟩
  · intro k i idx
    rw [f.same k (not_length idx),completed state idx]
  · intro k ne other
    simp [f.same k ne,state.other _ ne other]

theorem initialization (obj raw : ObjectId) (parts : List TemplatePart) :
    initializeTemplate obj raw parts =
      Program.bind (entries obj raw 0 parts) (fun _ =>
      Program.bind (setIntegrityLevel raw .frozen) (fun _ =>
      Program.bind (definePropertyOrThrow obj rawKey (templateDescriptor (.object raw) false)) (fun _ =>
      Program.bind (setIntegrityLevel obj .frozen) (fun _ => .done ())))) := by
  simp only [initializeTemplate,entries,Bind.bind,Program.bind_assoc]
  rfl

/-- For a fixed pair of fresh allocations the initializer has exactly
one possible run result. No idealized freeze or property-definition
operation is used in the execution. -/
theorem build (arrays : Arrays δ) (r : Realm) (h : Heap)
    (diff : raw ≠ obj) (bound : parts.length < 2^32) :
    ∃ ready, Exact δ (pair h r parts.length obj raw) (initializeTemplate obj raw parts) ready () ∧
      Frame obj raw h ready ∧ Built r parts obj raw ready := by
  let cell := initial r parts.length
  have firstFrame : Frame obj raw h (pair h r parts.length obj raw) :=
    (Frame.left _ _ _ cell).trans (Frame.right _ _ _ cell)
  obtain ⟨filled,c,b,writes,f0,live,second,a,d⟩ :=
    fill arrays diff (pair_live (h := h) (r := r) (n := parts.length) diff) (Heap.get_set ..)
      (start r cookedValue bound) (start r rawValue bound) parts rfl (Nat.zero_le _)
  obtain ⟨sealedRaw,y,frozen,f1,orig,locked,fr⟩ := freeze arrays second d.ok
  have still : sealedRaw.objects obj = some c := (f1.other obj diff.symm diff.symm).trans live
  obtain ⟨defRaw,withLink⟩ := install_raw arrays still a raw
  let named := sealedRaw.set obj (withRaw c raw)
  have current : named.objects obj = some (withRaw c raw) := Heap.get_set ..
  obtain ⟨ready,x,last,f2,final,finished,done⟩ := freeze arrays current withLink
  have saved : ready.objects raw = some y :=
    (f2.other raw diff diff).trans ((Heap.get_other _ _ _ _ diff).trans orig)
  refine ⟨ready,?_,?_,diff,⟨x,final,cooked_image a finished done⟩,⟨y,saved,original_image d locked fr⟩⟩
  · rw [initialization]
    exact writes.bind (frozen.bind (defRaw.bind (last.bind (.done _ _ _))))
  · have frame1 : Frame obj raw filled sealedRaw :=
      ⟨f1.templates,fun i _ ne => f1.other i ne ne⟩
    have frame2 : Frame obj raw named ready :=
      ⟨f2.templates,fun i ne _ => f2.other i ne ne⟩
    exact (((firstFrame.trans f0).trans frame1).trans (.left ..)).trans frame2

end Ecma262.Runtime.TemplateAudit
