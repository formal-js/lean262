module

public import Ecma262.Runtime.Runner.Waiters.Path
public import Ecma262.Runtime.Runner.Waiters.Invariant
public import Ecma262.Runtime.Runner.Waiters.Execution
public import Ecma262.Memory.Sequential.Timeline

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory Memory.Waiters

theorem Trace.path (tr : Trace a block log s) : Nonempty (Path block log.length s) := by
  induction tr with
  | start => exact ⟨Path.empty _⟩
  | event prior m plain ih =>
    obtain ⟨path⟩ := ih
    have inv := prior.invariant
    have next := inv.event m plain
    refine ⟨path.snoc _ _ ⟨0,by decide⟩ .idle (.inr (by simp)) ?_ ?_
      (fun _ => next.bound) (fun x y h => next.bound (next.edges x y h).2.1)⟩
    · exact fun _ => ⟨fun h => ⟨h,inv.bound h⟩,And.left⟩
    · exact fun x y => ⟨fun h => ⟨h,inv.bound (inv.edges x y h).2.1⟩,And.left⟩
  | @move log s _ op t v flag prior protocol step ih =>
    obtain ⟨path⟩ := ih
    obtain ⟨now,tick⟩ := atTick protocol step
    have inv := prior.invariant
    have ext := step.extension
    have next := inv.extend ext
    refine ⟨path.snoc _ _ now tick (by cases flag <;> simp) ?_ ?_
      (fun _ => next.bound) (fun x y h => next.bound (next.edges x y h).2.1)⟩
    · intro r
      refine ⟨fun h => ⟨(ext.syncs r).mpr (.inl h),inv.bound h⟩,?_⟩
      rintro ⟨mem,lt⟩
      rcases (ext.syncs r).mp mem with same | ⟨_,rfl⟩
      · exact same
      · exact False.elim (Nat.lt_irrefl _ lt)
    · intro x y
      refine ⟨fun h => ⟨ext.keep _ _ h,inv.bound (inv.edges x y h).2.1⟩,?_⟩
      rintro ⟨mem,lt⟩
      rcases ext.edges x y mem with same | ⟨_,rfl,_⟩
      · exact same
      · exact False.elim (Nat.lt_irrefl _ lt)


variable {a : Agent} {h : Heap}

private theorem locate (inv : Invariant a h.memoryEvents h.waiters)
    (ref : Sync) : ref ∈ h.waiters.syncs ↔
    ∃ e, (execution a h).event e = .synchronize ∧ eventRef (execution a h) e = ref := by
  constructor
  · intro mem
    have lt := inv.bound mem
    obtain ⟨owner,ev⟩ := (inv.syncs ref).mp mem
    rw [List.getElem?_eq_getElem lt] at ev
    exact ⟨⟨ref.index,lt⟩,Option.some.inj ev,by cases ref; simp_all only [eventRef,execution,
      Single.execution,Single.candidate]⟩
  · rintro ⟨e,ev,rfl⟩
    refine (inv.syncs _).mpr ⟨rfl,?_⟩
    change (h.memoryEvents[e.val]?).map _ = _
    rw [List.getElem?_eq_getElem e.isLt]
    exact congrArg some ev

private theorem predecessors (inv : Invariant a h.memoryEvents h.waiters) :
    ∃ prev : Fin h.memoryEvents.length → Option (Fin h.memoryEvents.length),
      ∀ e f, (execution a h).agentSync e f ↔ prev f = some e := by
  classical
  let x := execution a h
  let prev := fun f => if ex : ∃ e, x.agentSync e f then some ex.choose else none
  refine ⟨prev,fun e f => ?_⟩
  unfold prev
  split
  next ex =>
    have chosen := ex.choose_spec
    constructor
    · intro hit
      exact congrArg some (Execution.ref_unique (x := x) (inv.unique _ _ _ chosen.1 hit.1))
    · intro eq
      exact Option.some.inj eq ▸ chosen
  next absent => exact ⟨fun hit => False.elim (absent ⟨e,hit⟩),fun eq => by contradiction⟩

/-- A timeline accounts for *every* prefix of the event log, including
critical sections whose first acquisition emits no event. -/
theorem Trace.timeline (tr : Trace a block h.memoryEvents h.waiters) :
    ∃ t : Sequential.Timeline (execution a h), t.schedule.canBlock = fun _ => block := by
  obtain ⟨p⟩ := tr.path
  have inv := tr.invariant
  obtain ⟨prev,pairs⟩ := predecessors inv
  refine ⟨⟨p.schedule,p.pos,prev,p.zero,p.advances,p.limit,⟨_,(p.tail _ (Nat.le_refl _)).2⟩,
    fun e f pred => ((pairs e f).mpr pred).2,?_,?_,pairs⟩,rfl⟩
  · intro k ref
    change ref ∈ (p.point k).syncs ↔ _
    rw [p.syncs,locate inv]
    constructor
    · rintro ⟨⟨e,ev,rfl⟩,lt⟩
      exact ⟨e,lt,ev,rfl⟩
    · rintro ⟨e,lt,ev,rfl⟩
      exact ⟨⟨e,ev,rfl⟩,lt⟩
  · rintro k ⟨u,v⟩
    change (u,v) ∈ (p.point k).edges ↔ _
    rw [p.edges]
    constructor
    · rintro ⟨hit,lt⟩
      obtain ⟨left,right,earlier⟩ := inv.edges _ _ hit
      obtain ⟨e,ev,rfl⟩ := (locate inv u).mp left
      obtain ⟨f,fv,rfl⟩ := (locate inv v).mp right
      exact ⟨e,f,lt,(pairs e f).mp ⟨hit,earlier,ev,fv⟩,rfl⟩
    · rintro ⟨e,f,lt,pred,eq⟩
      cases eq
      exact ⟨((pairs e f).mpr pred).1,lt⟩

end Ecma262.Runtime.Runner.Waiters
