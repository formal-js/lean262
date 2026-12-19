module

public import Ecma262.Runtime.ZipAudit
public import Ecma262.Runtime.EnvironmentRecords.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {δ : Dispatch} {z next : ZipState} {h f : Heap} {out : Value}
    {left right : Slots} {results : List Value}

/-- #sec-iteratorzip. A row that actually yields, from left to right.
The prefix contains the updated slots. The suffix on the input side
contains the original records. Each output column accounts for its
effects, its value and its next state at that same position. -/
inductive Columns (δ : Dispatch) (r : Realm) (z : ZipState) :
    Heap → Slots → Slots → Heap → Slots → List Value → Prop
  | endRow {h l} : Columns δ r z h l [] h [] []
  | inactive {h l rest f tail vs v}
      (padding : z.padding[l.length]? = some v)
      (more : Columns δ r z h (l ++ [none]) rest f tail vs) :
      Columns δ r z h l (none :: rest) f (none :: tail) (v :: vs)
  | value {h l rest f tail vs it m returned v}
      (read : Runs δ h (IteratorRecord.stepValue it r) m (.ok (returned,.ok (some v))))
      (more : Columns δ r z m (l ++ [some it]) rest f tail vs) :
      Columns δ r z h l (some it :: rest) f (some it :: tail) (v :: vs)
  | exhausted {h l rest f tail vs it m returned v}
      (read : Runs δ h (IteratorRecord.stepValue it r) m (.ok (returned,.ok none)))
      (mode : z.mode = .longest)
      (live : (l.filterMap id ++ rest.filterMap id).isEmpty ≠ true)
      (padding : z.padding[l.length]? = some v)
      (more : Columns δ r z m (l ++ [none]) rest f tail vs) :
      Columns δ r z h l (some it :: rest) f (none :: tail) (v :: vs)

private theorem unpack (ok : Runs δ h (scan r z left results right) f (.ok (some (out,next)))) :
    ∃ mid tail vs, Columns δ r z h left right mid tail vs ∧
      next = {z with slots := left ++ tail} ∧
      Runs δ mid (finishResults r z.keys (results ++ vs)) f (.ok out) := by
  induction right generalizing h left results with
  | nil =>
    rw [scan] at ok
    obtain ⟨_,_,done,last⟩ := normal_iff.mp ok
    cases last
    exact ⟨_,_,_,.endRow,by rw [List.append_nil],by simpa⟩
  | cons slot rest ih =>
    have extend : ∀ m x v, Runs δ m (scan r z (left ++ [x]) (results ++ [v]) rest)
        f (.ok (some (out,next))) →
        (∀ mid tail vs, Columns δ r z m (left ++ [x]) rest mid tail vs →
          Columns δ r z h left (slot :: rest) mid (x :: tail) (v :: vs)) →
        ∃ mid tail vs, Columns δ r z h left (slot :: rest) mid tail vs ∧
          next = {z with slots := left ++ tail} ∧
          Runs δ mid (finishResults r z.keys (results ++ vs)) f (.ok out) := by
      intro m x v more build
      obtain ⟨mid,tail,vs,cols,eq,write⟩ := ih more
      exact ⟨_,_,_,build _ _ _ cols,by simpa using eq,by simpa using write⟩
    cases slot with
    | none =>
      rw [scan] at ok
      obtain ⟨v,pad,more⟩ := EnvironmentRecords.required_iff.mp ok
      exact extend h none v more fun _ _ _ => .inactive pad
    | some it =>
      rw [scan] at ok
      obtain ⟨m,⟨_,e|(_|v)⟩,read,more⟩ := normal_iff.mp ok
      · cases close_normal more
      · simp only at more
        cases mode : z.mode with
        | shortest => simp only [mode] at more; cases close_normal more
        | strict =>
          simp only [mode] at more
          split at more
          · cases strict_done more
          · exact (mismatch_abrupt more).elim
        | longest =>
          simp only [mode] at more
          split at more
          · cases more
          · rename_i live
            obtain ⟨v,pad,rest⟩ := EnvironmentRecords.required_iff.mp more
            rw [← mode]
            exact extend m none v rest fun _ _ _ => .exhausted read mode live pad
      · exact extend m (some it) v more fun _ _ _ => .value read

private theorem pack {tail : Slots} {vs : List Value} {mid : Heap}
    (cols : Columns δ r z h left right mid tail vs)
    (write : Runs δ mid (finishResults r z.keys (results ++ vs)) f (.ok out)) :
    Runs δ h (scan r z left results right) f (.ok (some (out,{z with slots := left ++ tail}))) := by
  induction cols generalizing results with
  | endRow =>
    rw [scan,List.append_nil]
    exact Runs.bind_normal (by simpa using write) .done
  | inactive pad _ ih =>
    rw [scan]
    refine EnvironmentRecords.required_iff.mpr ⟨_,pad,?_⟩
    simpa using ih (results := results ++ [_]) (by simpa using write)
  | value read _ ih =>
    rw [scan]
    refine Runs.bind_normal read ?_
    simpa using ih (results := results ++ [_]) (by simpa using write)
  | exhausted read mode live pad _ ih =>
    rw [scan]
    refine Runs.bind_normal read ?_
    simp only [mode,live]
    refine EnvironmentRecords.required_iff.mpr ⟨_,pad,?_⟩
    simpa [mode] using ih (results := results ++ [_]) (by simpa using write)

theorem columns_iff :
    Runs δ h (Zip.step r z) f (.ok (some (out,next))) ↔
      z.slots.isEmpty ≠ true ∧ ∃ mid tail vs, Columns δ r z h [] z.slots mid tail vs ∧
        next = {z with slots := tail} ∧ Runs δ mid (finishResults r z.keys vs) f (.ok out) := by
  rw [step]
  split
  · constructor
    · intro bad; cases bad
    · rintro ⟨ne,_⟩; contradiction
  · rename_i live
    constructor
    · intro ok
      obtain ⟨mid,tail,vs,cols,eq,done⟩ := unpack ok
      exact ⟨live,mid,tail,vs,cols,eq,done⟩
    · rintro ⟨_,mid,tail,vs,cols,rfl,done⟩
      exact pack (results := []) cols done

variable {mid : Heap} {tail : Slots} {vs : List Value}

theorem Columns.retained (cols : Columns δ r z h left right mid tail vs)
    {i : Nat} {it : IteratorRecord} (kept : tail[i]? = some (some it)) :
    right[i]? = some (some it) := by
  induction cols generalizing i with
  | endRow => simp at kept
  | inactive _ _ ih | exhausted _ _ _ _ _ ih =>
    cases i with
    | zero => simp at kept
    | succ i => exact ih kept
  | value _ _ ih =>
    cases i with
    | zero => exact kept
    | succ i => exact ih kept

theorem Columns.padded (cols : Columns δ r z h left right mid tail vs)
    {i : Nat} (closed : tail[i]? = some none) :
    vs[i]? = z.padding[left.length + i]? := by
  induction cols generalizing i with
  | endRow => simp at closed
  | inactive pad _ ih | exhausted _ _ _ pad _ ih =>
    cases i with
    | zero => exact pad.symm
    | succ i => simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih (i := i) closed
  | value _ _ ih =>
    cases i with
    | zero => simp at closed
    | succ i => simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih (i := i) closed

theorem Columns.stable (cols : Columns δ r z h left right mid tail vs)
    (mode : z.mode ≠ .longest) : tail = right := by
  induction cols with
  | endRow => rfl
  | inactive _ _ ih | value _ _ ih => rw [ih]
  | exhausted _ eq _ _ _ _ => contradiction

/-- Finite sequence of yields. Intervening activity between two
resumptions is unrestricted. The next closure always gets the state
returned by the preceding row. -/
inductive Prefix (δ : Dispatch) (r : Realm) : ZipState → List Value → ZipState → Prop
  | nil {first} : Prefix δ r first [] first
  | cons {before after first second v rest last}
      (row : Runs δ before (Zip.step r first) after (.ok (some (v,second))))
      (more : Prefix δ r second rest last) : Prefix δ r first (v :: rest) last

theorem Prefix.retained {i : Nat} {it : IteratorRecord} (rows : Prefix δ r z vs next)
    (live : next.slots[i]? = some (some it)) : z.slots[i]? = some (some it) := by
  induction rows with
  | nil => exact live
  | cons row _ ih =>
    obtain ⟨_,_,_,_,cols,rfl,_⟩ := columns_iff.mp row
    exact cols.retained (ih live)

theorem Prefix.stable (rows : Prefix δ r z vs next) (mode : z.mode ≠ .longest) :
    next = z := by
  induction rows with
  | nil => rfl
  | cons row _ ih =>
    obtain ⟨_,_,_,_,cols,rfl,_⟩ := columns_iff.mp row
    rw [ih mode,cols.stable mode]

end Ecma262.Runtime.ZipAudit
