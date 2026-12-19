module

public import Ecma262.Runtime.IteratorConstructors.From

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open WeakConstructors (enter)
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o fn obj : ObjectId} {m : Method}
  {recv v src : Value} {args : List Value} {c : Cell}
local notation "dispatch" => ecmaDispatch initial opts host policy

private theorem keep {k : Key} {prop : Property}
    (seen : own h o k = some prop) (fresh : h.objects obj = none) (cell : Cell) :
    (h.set obj cell).objects o = h.objects o := by
  apply Heap.get_other
  intro eq; subst o
  simp [own,fresh] at seen

private theorem keepOwn {k : Key} {prop : Property}
    (seen : own h o k = some prop) (fresh : h.objects obj = none) (cell : Cell) :
    own (h.set obj cell) o k = some prop := by
  rw [own,keep seen fresh]
  exact seen

private theorem keepPlain {p : ObjectId}
    (seen : Plain h o p) (fresh : h.objects obj = none) (cell : Cell) :
    Plain (h.set obj cell) o p := by
  obtain ⟨c,found,rest⟩ := seen.live
  have ne : o ≠ obj := by intro e; subst o; rw [fresh] at found; contradiction
  exact ⟨c,(Heap.get_other _ _ _ _ ne).trans found,rest⟩

theorem Installed.extend (live : Installed r h) (fresh : h.objects obj = none) (cell : Cell) :
    Installed r (h.set obj cell) := by
  refine ⟨live.ctor.after (Heap.get_other _ _ _ _ (live.ctor.fresh_ne fresh)),
    keepOwn live.global fresh _,keepOwn live.forward fresh _,keepOwn live.helperTag fresh _,?_,?_,
    fun p mem => keepPlain (live.parents p mem) fresh _,?_,?_⟩
  · rw [own,keep live.global fresh]; exact live.noAsyncGlobal
  · obtain ⟨_,found,_⟩ := live.async.live
    have ne : r.asyncIteratorProto ≠ obj := by intro e; subst obj; rw [fresh] at found; contradiction
    rw [own,Heap.get_other _ _ _ _ ne]; exact live.noAsyncCtor
  · intro m mem
    obtain ⟨fn,link⟩ := live.methods m mem
    exact ⟨fn,keepOwn link.descriptor fresh _,
      link.entry.after (Heap.get_other _ _ _ _ (link.entry.fresh_ne fresh))⟩
  · intro a
    obtain ⟨g,s,pair⟩ := live.access a
    exact ⟨g,s,keepOwn pair.descriptor fresh _,
      pair.getter.after (Heap.get_other _ _ _ _ (pair.getter.fresh_ne fresh)),
      pair.setter.after (Heap.get_other _ _ _ _ (pair.setter.fresh_ne fresh))⟩

theorem Installed.inherits (live : Installed r h) (member : m ∈ catalog r)
    (found : h.objects o = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (parent : c.base.prototype = some (m.site.target r))
    (missing : c.base.own m.prop = none) :
    ∃ fn, Runs dispatch h (get o m.prop) h (.ok (.object fn)) ∧ Linked r h m fn := by
  obtain ⟨fn,link⟩ := live.methods m member
  exact ⟨fn,inherited found kind plain parent missing (link.lookup live _),link⟩

theorem Installed.asyncFromSync (live : Installed r h) (op : AsyncFromSyncAudit.Op)
    (found : h.objects o = some (AsyncFromSyncAudit.wrapper r it)) :
    ∃ fn, Runs dispatch h (get o (.str op.name)) h (.ok (.object fn)) ∧
      PromiseAudit.Code r h fn (.asyncIterator op.method) := by
  have mem : named .fromSync op.name 0 (.async op.method) ∈ catalog r := by
    cases op <;> simp [catalog,AsyncFromSyncAudit.Op.name,AsyncFromSyncAudit.Op.method]
  obtain ⟨fn,get,link⟩ := live.inherits (initial := initial) (opts := opts)
    (host := host) (policy := policy) mem found rfl rfl rfl rfl
  exact ⟨fn,get,link.promiseCode⟩

def empty : HelperState := .lazy (.concat [] none)

theorem Linked.concat_empty (link : Linked r h m fn) (tag : m.code = .lazy .concat)
    (fresh : h.objects o = none) (recv : Value) :
    Runs dispatch h (call (.object fn) recv []) (h.set o (helper r (enter h r fn) empty))
      (.ok (.object o)) :=
  (link.lazy_iff tag).mpr ⟨enter h r fn,.concat [] none,o,.done,fresh,rfl,rfl⟩

def closed (r : Realm) (source : Heap) : Cell :=
  {helper r source empty with helper := some ⟨r,source.contexts.head?.bind (·.origin),.completed⟩}

/-- The suspended-start return case marks the generator completed, closes
the empty iterator list and publishes a fresh result in the method realm. -/
theorem Linked.close_empty (link : Linked r h m fn) (tag : m.code = .helperReturn)
    {source : Heap} (live : h.objects o = some (helper r source empty)) (fresh : h.objects obj = none)
    (args : List Value) :
    Runs dispatch h (call (.object fn) (.object o) args)
      (Enumeration.publish r (h.set o (closed r source)) obj .undefined true) (.ok (.object obj)) := by
  have ne : obj ≠ o := by intro e; subst obj; rw [fresh] at live; contradiction
  let base := enter h r fn
  let updated := base.set o (closed r source)
  have found : base.objects o = some (helper r source empty) := live
  have unused : updated.objects obj = none := (Heap.get_other _ _ _ _ ne).trans fresh
  have published := ContainerIterators.result initial opts host policy unused r .undefined true
  apply link.normal_iff.mpr
  refine ⟨Enumeration.publish r updated obj .undefined true,?_,rfl⟩
  rw [tag]
  refine .step (.read found) (.step (.read found) (.step (.write found) ?_))
  exact Runs.bind_normal (k := fun id => .done (Value.object id)) published .done

end Ecma262.Runtime.IteratorConstructors
