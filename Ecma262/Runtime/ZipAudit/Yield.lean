module

public import Ecma262.Runtime.ZipAudit.Initial

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {r : Realm} {z next : ZipState} {left right : Slots} {results : List Value}
    {δ : Dispatch} {h final : Heap} {out : Value} {its : List IteratorRecord} {p : Outcome α}

private theorem origin (a : Reply) {v : α}
    (ok : IteratorRecord.closeDecision p a = .ok v) : p = .ok v := by
  unfold IteratorRecord.closeDecision at ok
  split at ok <;> first | contradiction | exact ok

private theorem prepared_normal {f : Heap} {v : α}
    (ok : Prepared r h p f (.ok v)) : p = .ok v := by
  rcases p with (_|_|_)|x
  · exact ok.2.symm
  · obtain ⟨_,_,_,eq⟩ := ok; contradiction
  · exact ok.2.symm
  · exact ok.2.symm

theorem close_normal {v : α} (ok : Runs δ h (iteratorCloseAll r its p) final (.ok v)) :
    p = .ok v := by
  obtain ⟨replies,steps⟩ := (close_iff its p).mp ok
  clear ok
  generalize its.reverse = order at steps
  induction order generalizing replies h p with
  | nil =>
    cases steps with
    | nil prep => exact prepared_normal prep
  | cons it tail ih =>
    cases steps with
    | cons prep head more =>
      have eq := origin _ (ih _ more)
      rw [eq] at prep
      exact prepared_normal prep

/-- Probing after the first iterator finishes in strict mode can only
return normally with a final done result. A later mismatch never yields. -/
theorem mismatch_abrupt {v : Row} (ok : Runs δ h (mismatch r its) final (.ok v)) : False := by
  obtain ⟨_,_,_,close⟩ := normal_iff.mp ok
  cases close_normal close

theorem strict_done {v : Row} (ok : Runs δ h (strictTail r its) final (.ok v)) :
    v = none := by
  induction its generalizing h with
  | nil => cases ok; rfl
  | cons i rest ih =>
    rw [strictTail] at ok
    obtain ⟨_,⟨_,e|(_|item)⟩,_,tail⟩ := normal_iff.mp ok
    · cases close_normal tail
    · exact ih tail
    · exact (mismatch_abrupt tail).elim

theorem pad_at (q : Valid {z with slots := left ++ none :: right}) :
    ∃ value, z.padding[left.length]? = some value := by
  have longest := q.nulls (by simp)
  have count : z.padding.length = (left ++ none :: right).length := q.padding longest
  have lt : left.length < z.padding.length := by simp [count]
  exact ⟨_,List.getElem?_eq_getElem lt⟩

private theorem progress {it : IteratorRecord}
    (q : Valid {z with slots := left ++ some it :: right})
    (mode : z.mode = .longest)
    (open' : (left.filterMap id ++ right.filterMap id).isEmpty ≠ true) :
    Valid {z with slots := left ++ none :: right} := by
  refine ⟨?_,?_,fun _ => mode,?_⟩
  · intro ks eq; simpa using q.keys ks eq
  · intro yes; simpa using q.padding yes
  · intro _
    change (left ++ none :: right).filterMap id ≠ []
    simp only [List.filterMap_append,List.filterMap_cons,id_eq]
    exact fun eq => open' (by rw [eq]; rfl)

/-- The new open iterator list is an ordered sublist of the old one.
This is about record occurrences, including duplicates. -/
structure Emitted (δ : Dispatch) (r : Realm) (z : ZipState)
    (final : Heap) (out : Value) (next : ZipState) : Prop where
  valid : Valid next
  mode : next.mode = z.mode
  keys : next.keys = z.keys
  padding : next.padding = z.padding
  arity : next.slots.length = z.slots.length
  remaining : List.Sublist (next.slots.filterMap id) (z.slots.filterMap id)
  finish : ∃ mid results, results.length = z.slots.length ∧
    Runs δ mid (finishResults r z.keys results) final (.ok out)

private theorem scan_ok (valid : Valid {z with slots := left ++ right})
    (aligned : results.length = left.length)
    (ok : Runs δ h (scan r z left results right) final (.ok (some (out,next)))) :
    Emitted δ r {z with slots := left ++ right} final out next := by
  induction right generalizing h left results with
  | nil =>
    rw [scan] at ok
    obtain ⟨mid,_,finish,done⟩ := normal_iff.mp ok
    cases done
    rw [List.append_nil] at valid ⊢
    exact ⟨valid,rfl,rfl,rfl,rfl,List.Sublist.refl _,_,_,aligned,finish⟩
  | cons slot rest ih =>
    have pass : ∀ (v : Value) (mid : Heap),
        Runs δ mid (scan r z (left ++ [slot]) (results ++ [v]) rest) final (.ok (some (out,next))) →
        Emitted δ r {z with slots := left ++ slot :: rest} final out next := by
      intro v mid run
      have eq : (left ++ [slot]) ++ rest = left ++ slot :: rest := by simp
      rw [← eq] at valid ⊢
      exact ih valid (by simp [aligned]) run
    cases slot with
    | none =>
      rw [scan] at ok
      obtain ⟨mid,v,_,run⟩ := normal_iff.mp ok
      exact pass v mid run
    | some it =>
      rw [scan] at ok
      obtain ⟨_,⟨_,e|(_|v)⟩,_,run⟩ := normal_iff.mp ok
      · cases close_normal run
      · simp only at run
        cases mode : z.mode with
        | shortest => simp only [mode] at run; cases close_normal run
        | strict =>
          simp only [mode] at run
          split at run
          · cases strict_done run
          · exact (mismatch_abrupt run).elim
        | longest =>
          simp only [mode] at run
          split at run
          · cases run
          · rename_i open'
            obtain ⟨mid,v,_,more⟩ := normal_iff.mp run
            have q := progress valid mode open'
            have eq : (left ++ [none]) ++ rest = left ++ none :: rest := by simp
            rw [← eq] at q
            have step := ih q (by simp [aligned]) more
            rw [eq] at step
            refine ⟨step.valid,step.mode.trans mode,step.keys,step.padding,?_,?_,?_⟩
            · simpa using step.arity
            · apply step.remaining.trans
              simp only [List.filterMap_append,List.filterMap_cons,id_eq]
              exact List.Sublist.append (List.Sublist.refl _) (.cons _ (List.Sublist.refl _))
            · simpa using step.finish
      · exact pass v _ run

theorem preserves (valid : Valid z)
    (ok : Runs δ h (Zip.step r z) final (.ok (some (out,next)))) :
    Emitted δ r z final out next := by
  rw [step] at ok
  split at ok
  · cases ok
  · exact scan_ok (z := z) (left := []) (results := []) valid rfl ok

end Ecma262.Runtime.ZipAudit
