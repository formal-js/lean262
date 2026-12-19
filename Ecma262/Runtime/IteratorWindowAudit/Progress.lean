module

public import Ecma262.Runtime.IteratorWindowAudit.Yield

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The initial capture of next is retained through every resumption.
A suspended windows buffer is either initial or exactly full. -/
inductive Ready (it : IteratorRecord) : LazyState → Prop
  | chunks {n : Nat} (pos : 0 < n) (small : n < 2^32) : Ready it (.chunks it n)
  | windows {n : Nat} {allow : Bool} {buf : List Value} (pos : 0 < n) (small : n < 2^32)
      (size : buf = [] ∨ buf.length = n) : Ready it (.windows it n allow buf)
  | take {q : Count} (valid : q.safe) : Ready it (.take it q.number)
  | drop {q : Count} (valid : q.safe) : Ready it (.drop it q.number)
  | short : Ready it .lastPartial

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {k : Kind}
  {h z : Heap} {n : Nat} {allow : Bool} {xs : List Value} {plan : Plan}
  {state next : LazyState} {v : Value}

theorem start_ready (valid : plan.valid) : Ready it (plan.start it) := by
  cases plan with
  | chunks n => exact .chunks valid.1 valid.2
  | windows n allow => exact .windows valid.1 valid.2 (.inl rfl)
  | take q =>
    obtain ⟨_,ok,rfl⟩ := valid
    exact .take ok
  | drop q =>
    obtain ⟨_,ok,rfl⟩ := valid
    exact .drop ok

theorem Ready.openIterators (ready : Ready it state) :
    (state = .lastPartial ∧ state.openIterators = []) ∨
    (state ≠ .lastPartial ∧ state.openIterators = [it]) := by
  cases ready <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨by intro; contradiction,rfl⟩

theorem emitted (ok : output r xs state h z (.ok (some (v,next)))) :
    next = state ∧ ∃ o, v = .object o ∧ ObjectLists.array r xs h z (.ok o) := by
  obtain ⟨_,o,placed,rfl,eq⟩ := followed_ok.mp ok
  cases eq
  exact ⟨rfl,o,rfl,placed⟩

theorem batch_ready (arrays : TemplateAudit.Arrays δ) (pos : 0 < n) (small : n < 2^32)
    (ok : Runs δ h (lazyStep r (k.resume it n [])) z (.ok (some (v,next)))) :
    Ready it next := by
  obtain ⟨vs,mid,_,full|last⟩ := (initial arrays pos).mp ok
  · obtain ⟨eq,ran⟩ := full
    rw [(emitted ran).1]
    cases k with
    | chunks => exact .chunks pos small
    | windows => exact .windows pos small (.inr eq)
  · obtain ⟨_,⟨_,_,ran⟩|⟨_,_,eq⟩⟩ := last
    · unfold short at ran
      split at ran
      · rw [(emitted ran).1]
        exact .short
      · cases ran.2
    · contradiction

theorem progress (arrays : TemplateAudit.Arrays δ) (ready : Ready it state)
    (ok : Runs δ h (lazyStep r state) z (.ok (some (v,next)))) :
    Ready it next := by
  cases ready with
  | short => cases ok
  | chunks pos small => exact batch_ready (k := .chunks) arrays pos small ok
  | @windows n allow buf pos small size =>
    rcases size with rfl|full
    · exact batch_ready (k := .windows allow) arrays pos small ok
    change run δ _ _ _ _ at ok
    rw [slide arrays pos full,followed_ok] at ok
    obtain ⟨_,_|x,_,tail⟩ := ok
    · cases tail.2
    rw [(emitted tail).1]
    exact .windows pos small (.inr (by rw [List.length_append,List.length_tail]; simp; omega))
  | @take q valid =>
    change run δ _ _ _ _ at ok
    rw [run_take valid,take] at ok
    split at ok
    · obtain ⟨answer,_,eq⟩ := ok
      rcases answer with e|(_|x) <;> first | cases eq | cases x <;> cases eq
    obtain ⟨_,_|x,_,tail⟩ := followed_ok.mp ok
    · cases tail.2
    cases tail.2
    exact .take (Count.pred_safe valid)
  | @drop q valid =>
    cases q with
    | finite n =>
      have eq := ((drop_yield (n := n) valid).mp ok).1
      rw [eq,←show Count.number (.finite 0) = .zero by decide +kernel]
      exact .drop (by exact (by decide : 0 < 2^53))
    | forever =>
      obtain ⟨_,_,_,⟨_,eq⟩|⟨_,_,eq⟩⟩ := forever.mp ok <;> cases eq

end Ecma262.Runtime.IteratorWindowAudit
