import Ecma262.Runtime.InvariantAudit.AccessorPop
import Ecma262.Runtime.ArrayFolds.Mutation
import Ecma262.Runtime.InvariantAudit.AccessorReflect

namespace Checks.Accessors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Invariants
open Ecma262.Runtime.InvariantAudit
open Ecma262.Runtime.InvariantAudit.Accessors
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {r : Realm} {h : Heap} {o fn err : ObjectId}

def slot := key "gate"
def gate (fn : ObjectId) : Property := ⟨.accessor (some fn) (some fn),true,false⟩
def receiver (fn : ObjectId) : Cell :=
  {base := (Ordinary.create none).put slot (gate fn)}

def before (h : Heap) (o fn : ObjectId) := h.set o (receiver fn)
def after (h : Heap) (o fn : ObjectId) := (before h o fn).set o (closed (receiver fn))
def last (r : Realm) (h : Heap) (o fn err : ObjectId) :=
  failure r (after h o fn) err

def events (r : Realm) (h : Heap) (o fn err : ObjectId) : List Invocation :=
  let a := before h o fn
  let b := after h o fn
  let c := last r h o fn err
  [⟨a,a,normal o (.own slot) (some (gate fn))⟩,
   ⟨a,b,normal o (.set slot (.object o) (.object o)) true⟩,
   ⟨b,b,normal o .extensible false⟩,
   ⟨b,b,normal o .ownKeys [slot]⟩,
   ⟨b,c,thrown o (.get slot (.object o)) (.object err)⟩,
   ⟨c,c,normal o (.own slot) (some (gate fn))⟩]

private theorem beginLive (entry : callable (before h o fn) (some fn)) :
    Live (· = o) (before h o fn) := by
  rintro _ rfl
  refine ⟨receiver fn,Heap.get_set ..,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  intro j p own
  by_cases eq : j = slot
  · simp [receiver,Ordinary.put,eq] at own
    subst p
    exact ⟨entry,entry⟩
  simp [receiver,Ordinary.put,Ordinary.create,eq] at own

private theorem startPath (h : Heap) (o fn : ObjectId) :
    Accessors.Path (before h o fn) slot (some fn) (some fn) o :=
  .here (c := receiver fn) (e := true) (z := false) (Heap.get_set ..)
    ⟨rfl,rfl,rfl,rfl⟩ (by simp [receiver,Ordinary.put,gate])

private theorem nextPath (h : Heap) (o fn : ObjectId) :
    Accessors.Path (after h o fn) slot (some fn) (some fn) o :=
  .here (c := closed (receiver fn)) (e := true) (z := false) (Heap.get_set ..)
    ⟨rfl,rfl,rfl,rfl⟩ (by simp [closed,Ordinary.preventExtensions,receiver,Ordinary.put,gate])

private theorem scope (entry : Prevent r (before h o fn) fn) (ne : fn ≠ o) :
    ∀ i ∈ events r h o fn err, Scope (· = o) (ecmaDispatch r) i := by
  have found : (before h o fn).objects o = some (receiver fn) := Heap.get_set ..
  have next : Prevent r (after h o fn) fn := entry_kept entry ne _
  intro i mem
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,True.intro⟩
  · exact ⟨rfl,_,_,startPath h o fn,setter_callback entry found ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,True.intro⟩
  · exact ⟨rfl,True.intro⟩
  · exact ⟨rfl,_,_,nextPath h o fn,getter_callback next⟩
  · exact ⟨rfl,True.intro⟩


private theorem execute (entry : Prevent r (before h o fn) fn) (ne : fn ≠ o)
    (free : h.objects err = none) (room : err ≠ o) :
    Trace r (ecmaDispatch r) (fun _ => False) (before h o fn) (events r h o fn err)
      (last r h o fn err) := by
  have found : (before h o fn).objects o = some (receiver fn) := Heap.get_set ..
  have later : (after h o fn).objects o = some (closed (receiver fn)) := Heap.get_set ..
  have final : (last r h o fn err).objects o = some (closed (receiver fn)) :=
    (Heap.get_other _ _ _ _ room.symm).trans later
  have fresh : (after h o fn).objects err = none :=
    (Heap.get_other _ _ _ _ room).trans ((Heap.get_other _ _ _ _ room).trans free)
  have init : Plain (receiver fn) := ⟨rfl,rfl,rfl,rfl⟩
  have done : Plain (closed (receiver fn)) := ⟨rfl,rfl,rfl,rfl⟩
  have next : Prevent r (after h o fn) fn := entry_kept entry ne _
  have uses : Implements (ecmaDispatch r) := ecma r {} {} none
  have ownBefore : Runs (ecmaDispatch r) (before h o fn) (invoke o (.own slot))
      (before h o fn) (.ok (some (gate fn))) := by
    apply (run_body (prog := .done (some (gate fn))) uses found init ?_).mpr .done
    simp [ordinaryBody,receiver,Ordinary.put]
  have ownAfter : Runs (ecmaDispatch r) (last r h o fn err) (invoke o (.own slot))
      (last r h o fn err) (.ok (some (gate fn))) := by
    apply (run_body (prog := .done (some (gate fn))) uses final done ?_).mpr .done
    simp [ordinaryBody,closed,Ordinary.preventExtensions,receiver,Ordinary.put]
  have blocked : Runs (ecmaDispatch r) (after h o fn) (invoke o .extensible)
      (after h o fn) (.ok false) :=
    (run_body (prog := .done false) uses later done rfl).mpr .done
  have keys : Runs (ecmaDispatch r) (after h o fn) (invoke o .ownKeys)
      (after h o fn) (.ok [slot]) := by
    have one : (closed (receiver fn)).base.ownPropertyKeys = [slot] :=
      List.perm_singleton.mp (ordinaryKeysPerm _)
    apply (run_body (prog := .done [slot]) uses later done ?_).mpr .done
    simp [ordinaryBody,one]
  unfold events
  refine .cons (step := ⟨_,_,normal o (.own slot) (some (gate fn))⟩)
    (.inl ⟨⟨rfl,⟨_,found,rfl⟩,Runs.expose_normal _ ownBefore⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal o (.set slot (.object o) (.object o)) true⟩)
    (.inl ⟨⟨rfl,⟨_,found,rfl⟩,Runs.expose_normal _
      (setter_closes entry found init (startPath h o fn))⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal o .extensible false⟩)
    (.inl ⟨⟨rfl,⟨_,later,rfl⟩,Runs.expose_normal _ blocked⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal o .ownKeys [slot]⟩)
    (.inl ⟨⟨rfl,⟨_,later,rfl⟩,Runs.expose_normal _ keys⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,thrown o (.get slot (.object o)) (.object err)⟩)
    (.inl ⟨⟨rfl,⟨_,later,rfl⟩,Runs.expose_thrown _
      (getter_throws next fresh (nextPath h o fn))⟩,True.intro⟩) ?_
  exact .cons (step := ⟨_,_,normal o (.own slot) (some (gate fn))⟩)
    (.inl ⟨⟨rfl,⟨_,final,rfl⟩,Runs.expose_normal _ ownAfter⟩,True.intro⟩) .nil

/-- Use the actual installed built-in for both getter and setter. The
frozen descriptor is observed before and after the state-changing setter
and a getter throw that allocates an error in the built-in's realm. -/
theorem installed (ins : ReflectAudit.Installed r h) (fresh : h.objects o = none)
    (free : h.objects err = none) (room : err ≠ o) :
    ∃ fn, ReflectAudit.Link r h .preventExtensions fn ∧
      Trace r (ecmaDispatch r) (fun _ => False) (before h o fn) (events r h o fn err)
        (last r h o fn err) ∧
      HistoryResult (· = o) (ecmaDispatch r) initial (before h o fn) (events r h o fn err)
        (last r h o fn err) := by
  obtain ⟨fn,link⟩ := ins.methods .preventExtensions
  have present : Prevent r h fn := link.2
  have ne : fn ≠ o := by
    rintro rfl
    obtain ⟨_,existsFn,_⟩ := present.live
    rw [fresh] at existsFn
    contradiction
  have entry : Prevent r (before h o fn) fn := entry_kept present ne _
  have run := execute entry ne free room
  exact ⟨fn,link,run,(Accessors.ecma_histories r {} {} none run (scope entry ne) (beginLive (prevent_callable entry))).1⟩


/-- The stronger data-only answer postcondition cannot be reused for
ordinary objects with callable accessors. The same target can return
true from Set without having a writable data property. -/
theorem stronger_fails (entry : Prevent r (before h o fn) fn) :
    Runs (ecmaDispatch r) (before h o fn) (invoke o (.set slot (.object o) (.object o)))
      (after h o fn) (.ok true) ∧
    ¬ Answer (before h o fn) (after h o fn) o (receiver fn)
      (.set slot (.object o) (.object o)) true := by
  have found : (before h o fn).objects o = some (receiver fn) := Heap.get_set ..
  refine ⟨setter_closes entry found ⟨rfl,rfl,rfl,rfl⟩ (startPath h o fn),?_⟩
  intro stronger
  have bad : true = false := stronger (gate fn) (by simp [receiver,Ordinary.put])
  contradiction

open ArrayCallbacks.Mutation (pair Pop)

/-- Read a getter on a separate target with a receiver whose length
is frozen at two. The built-in pop getter deletes "1", then throws.
The descriptor at length is unchanged and the deleted key stays gone. -/
theorem deleting_getter {t : ObjectId} (installed : Flatten.Installed r h)
    (fresh : h.objects o = none) (other : h.objects t = none) (free : h.objects err = none)
    (diff : t ≠ o) (room : err ≠ o) (space : err ≠ t) :
    ∃ fn, let start := before (h.set o (pair false true)) t fn
          let i := getterEvent r start t o err slot true
          Pop r start fn ∧ realized r (ecmaDispatch r) i ∧
          Checked (· = t) (ecmaDispatch r) initial i ∧
          (pair false true).base.own (key "1") ≠ none ∧
          ∃ u, i.after.objects o = some u ∧ u.base.own (key "1") = none ∧
            u.base.own lengthKey = some (ArrayInstances.lengthProp 2 false) := by
  obtain ⟨fn,pop⟩ := ArrayFolds.Sparse.pop_entry installed
  obtain ⟨u,found,_,_,yes,_⟩ := pop.live
  have notO : fn ≠ o := by rintro rfl; rw [fresh] at found; contradiction
  have notT : fn ≠ t := by rintro rfl; rw [other] at found; contradiction
  let start := before (h.set o (pair false true)) t fn
  have same : start.objects fn = h.objects fn :=
    (Heap.get_other _ _ _ _ notT).trans (Heap.get_other _ _ _ _ notO)
  have ok : Pop r start fn := pop.after same
  have active : callable start (some fn) :=
    (callable_some _ _).mpr ⟨u,same.trans found,yes⟩
  have current : start.objects o = some (pair false true) :=
    (Heap.get_other _ _ _ _ diff.symm).trans (Heap.get_set ..)
  have vacant : start.objects err = none :=
    (Heap.get_other _ _ _ _ space).trans ((Heap.get_other _ _ _ _ room).trans free)
  exact ⟨fn,ok,pop_getter current ok vacant (startPath _ _ _) (beginLive active) rfl
    (fun _ => .inl rfl)⟩


end Checks.Accessors
