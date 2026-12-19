module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Frame

@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- Visited records are stored in opposite chronological directions.
The immediate schedule may permute a pending list, never its elements.
An unvisited level has no snapshot and no pending names. -/
structure Tracks (f : Frontier) (s : ForInIterator) : Prop where
  current : f.current = s.object
  ready : f.ready = []
  seen : f.visited = s.visited.reverse
  unbuffered : s.buffered = none
  pending : if s.objectVisited then ∃ ns, f.unprocessed = some ns ∧ s.remaining.Perm ns
    else f.unprocessed = none ∧ s.remaining = []

variable {f : Frontier} {s : ForInIterator} {obj : ObjectId}

theorem Tracks.start (plain : s.buffered = none)
    (empty : s.objectVisited = false → s.remaining = []) :
    Tracks (resumeFrontier s) s := by
  refine ⟨by simp [resumeFrontier,plain],by simp [resumeFrontier,plain],
    by simp [resumeFrontier,plain],plain,?_⟩
  split
  · rename_i old
    exact ⟨_,by simp [resumeFrontier,plain,old],List.Perm.refl _⟩
  · rename_i fresh
    simp [resumeFrontier,plain,fresh,empty (Bool.eq_false_iff.mpr fresh)]

theorem Tracks.fresh (fit : Tracks f s) (newLevel : s.objectVisited = false) :
    f.unprocessed = none ∧ s.remaining = [] := by
  simpa only [newLevel,Bool.false_eq_true,ite_false] using fit.pending

theorem Tracks.old (fit : Tracks f s) (level : s.objectVisited = true) :
    ∃ names, f.unprocessed = some names ∧ s.remaining.Perm names := by
  simpa only [level,ite_true] using fit.pending

theorem Tracks.snapshot (fit : Tracks f s) (newLevel : s.objectVisited = false)
    (keys : List Key) (p : Policy) :
    Tracks {f with unprocessed := some (stringKeysOnly keys)} (schedule p obj s keys) := by
  refine ⟨fit.current,fit.ready,fit.seen,fit.unbuffered,?_⟩
  have perm := schedule_new p obj s newLevel keys
  rw [(fit.fresh newLevel).2,List.nil_append] at perm
  exact ⟨_,rfl,perm⟩

theorem Tracks.shuffle (fit : Tracks f s) (oldLevel : s.objectVisited = true) (p : Policy) :
    Tracks f (schedule p obj s []) := by
  obtain ⟨names,waiting,perm⟩ := fit.old oldLevel
  refine ⟨fit.current,fit.ready,fit.seen,fit.unbuffered,?_⟩
  have sorted : (schedule p obj s []).remaining.Perm s.remaining := by
    simp only [schedule,oldLevel,ite_true]
    exact p.no_refresh _
  exact ⟨_,waiting,sorted.trans perm⟩

theorem Tracks.refresh (fit : Tracks f s) (level : s.objectVisited = true)
    (pending : f.unprocessed = some names) (keys : List Key) (p : Policy) :
    Tracks {f with unprocessed := some (names ++ p.additions (cursor obj s) (stringKeysOnly keys))}
      (schedule p obj s keys) := by
  obtain ⟨ns,waiting,perm⟩ := fit.old level
  cases Option.some.inj (waiting.symm.trans pending)
  refine ⟨fit.current,fit.ready,fit.seen,fit.unbuffered,?_⟩
  have shuffled : (schedule p obj s keys).remaining.Perm
      (s.remaining ++ p.additions (cursor obj s) (stringKeysOnly keys)) := by
    simp only [schedule,level,ite_true,Policy.resume]
    exact Reordering.permutation _
  exact ⟨_,rfl,shuffled.trans (perm.append_right _)⟩

theorem strings_unique {keys : List Key} (unique : keys.Nodup) : (stringKeysOnly keys).Nodup := by
  induction keys with
  | nil => exact .nil
  | cons key keys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    cases key with
    | sym => exact ih rest
    | str k => exact List.nodup_cons.mpr ⟨fun mem => fresh ((string_keys keys k).mp mem),ih rest⟩

theorem Tracks.discoveries (fit : Tracks f s) (level : s.objectVisited = true)
    (pending : f.unprocessed = some names) (keys : List Key) (p : Policy) :
    ∀ k ∈ p.additions (cursor obj s) (stringKeysOnly keys),
      Key.str k ∈ keys ∧ k ∉ names ∧ k ∉ f.visited := by
  obtain ⟨ns,waiting,perm⟩ := fit.old level
  cases Option.some.inj (waiting.symm.trans pending)
  intro k mem
  simp [Policy.additions,cursor,string_keys] at mem
  exact ⟨mem.1,fun seen => mem.2.1.2 (perm.mem_iff.mpr seen),
    by simpa only [fit.seen,List.mem_reverse] using mem.2.1.1⟩

theorem Tracks.pop (fit : Tracks f s) (level : s.objectVisited = true)
    (head : s.remaining = name :: rest) :
    ∃ left right, f.unprocessed = some (left ++ name :: right) ∧
      Tracks {f with unprocessed := some (left ++ right)} {s with remaining := rest} := by
  obtain ⟨ns,waiting,perm⟩ := fit.old level
  rw [head] at perm
  obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp (.head _))
  refine ⟨left,right,waiting,fit.current,fit.ready,fit.seen,fit.unbuffered,?_⟩
  simp only [level,ite_true]
  exact ⟨_,rfl,(perm.trans List.perm_middle).cons_inv⟩

theorem Tracks.mark (fit : Tracks f s) (name : JSString) :
    Tracks {f with visited := name :: f.visited} {s with visited := s.visited ++ [name]} :=
  ⟨fit.current,fit.ready,by simp [fit.seen],fit.unbuffered,fit.pending⟩

theorem Tracks.end_level (fit : Tracks f s) (level : s.objectVisited = true)
    (empty : s.remaining = []) : f.unprocessed = some [] := by
  obtain ⟨ns,waiting,perm⟩ := fit.old level
  rw [empty] at perm
  simpa using waiting.trans (congrArg some perm.symm.eq_nil)

theorem Tracks.parent (fit : Tracks f s) (empty : s.remaining = []) (proto : Option ObjectId) :
    Tracks {f with current := proto,unprocessed := none}
      {s with object := proto,objectVisited := false} :=
  ⟨rfl,fit.ready,fit.seen,fit.unbuffered,rfl,empty⟩

end Ecma262.Runtime.Enumeration.Immediate
