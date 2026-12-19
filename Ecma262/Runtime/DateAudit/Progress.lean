module

public import Ecma262.Runtime.DateAudit.Rows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {o : ObjectId} {s t u : State} {c d e : Cell} {v : Value}
  {x : Row} {h g : Heap} {ks ls : List Key}

def Kept (o : ObjectId) (h g : Heap) : Prop :=
  ∀ j z, j ≠ o → h.objects j = some z → g.objects j = some z

def Source.Made (r : Realm) (o : ObjectId) (h : Heap) (v : Value) : Source → Prop
  | .direct value => v = value
  | .function name n op =>
    ∃ f, v = .object f ∧ f ≠ o ∧
      h.objects f = some (builtFunction r op r.functionProto n name name)

theorem Source.Made.keep {a : Source} (made : a.Made r o h v) (more : Kept o h g) :
    a.Made r o g v := by
  cases a with
  | direct => exact made
  | function =>
    obtain ⟨f,eq,ne,found⟩ := made
    exact ⟨f,eq,ne,more _ _ ne found⟩

/-- The Annex B alias, when selected, points to exactly the object stored
in the primary property. It receives no second allocation or new name. -/
def Row.Holds (r : Realm) (o : ObjectId) (h : Heap) (c : Cell) (x : Row) : Prop :=
  ∃ v, x.source.Made r o h v ∧
    c.base.own (toKey r x.name) = some ⟨.data v x.writable,false,x.configurable⟩ ∧
    (x.aliasGMT = true → c.base.own (key "toGMTString") = some ⟨.data v true,false,true⟩)

structure Ready (s : State) (o : ObjectId) (c : Cell) : Prop where
  live : s.heap.objects o = some c
  shape : OrdinaryTarget c
  clear : Clear s

structure Progress (o : ObjectId) (s t : State) (c d : Cell) (ks : List Key) : Prop where
  ready : Ready t o d
  kept : Kept o s.heap t.heap
  flavor : d.flavor = c.flavor
  typed : d.typedArray = c.typedArray
  date : d.dateValue = c.dateValue
  proto : d.base.prototype = c.base.prototype
  ext : d.base.extensible = c.base.extensible
  order : d.base.order = c.base.order ++ ks
  untouched : ∀ k ∉ ks, d.base.own k = c.base.own k

theorem Ready.same (start : Ready s o c) : Progress o s s c c [] :=
  ⟨start,fun _ _ _ live => live,rfl,rfl,rfl,rfl,rfl,by simp,fun _ _ => rfl⟩

theorem Progress.trans (first : Progress o s t c d ks) (next : Progress o t u d e ls) :
    Progress o s u c e (ks ++ ls) := by
  refine ⟨next.ready,fun j z ne live => next.kept _ _ ne (first.kept j z ne live),
    next.flavor.trans first.flavor,next.typed.trans first.typed,next.date.trans first.date,
    next.proto.trans first.proto,next.ext.trans first.ext,?_,?_⟩
  · simp [next.order,first.order]
  · intro k absent
    simp only [List.mem_append,not_or] at absent
    exact (next.untouched k absent.2).trans (first.untouched k absent.1)

theorem Progress.holds (p : Progress o s t c d ks) (seen : x.Holds r o s.heap c)
    (disjoint : ∀ k ∈ x.keys r, k ∉ ks) : x.Holds r o t.heap d := by
  obtain ⟨v,made,own,alias⟩ := seen
  refine ⟨v,made.keep p.kept,(p.untouched _ (disjoint _ ?_)).trans own,fun on =>
    (p.untouched _ (disjoint _ ?_)).trans (alias on)⟩
  · exact List.mem_map.mpr ⟨_,.head _,rfl⟩
  · exact List.mem_map.mpr ⟨some gmt,by simp [Row.names,on],rfl⟩

private theorem write (start : Ready s o c) (k : Key) (v : Value) (w cfg : Bool)
    (absent : c.base.own k = none) :
    ∃ t d, Progress o s t c d [k] ∧
      Runs (stageDispatch r) s.heap (installData o k v w cfg) t.heap (.ok ()) ∧
      d.base.own k = some ⟨.data v w,false,cfg⟩ := by
  let d := data c k v w cfg
  let t : State := ⟨s.heap.set o d,s.next⟩
  have fresh : k ∉ c.base.order := by
    intro mem
    have := (c.base.domain _).mp mem
    simp [absent] at this
  refine ⟨t,d,⟨⟨Heap.get_set _ _ _,start.shape,start.clear.preserves _ _ _ start.live⟩,
    fun _ _ ne found => (Heap.get_other _ _ _ _ ne).trans found,
    rfl,rfl,rfl,rfl,rfl,?_,?_⟩,add_data r _ _ _ _ _ _ _ start.live start.shape absent,?_⟩
  · simp [d,data,Ordinary.put,fresh]
  · intro j diff
    simp [d,data,Ordinary.put,show j ≠ k by simpa using diff]
  · simp [d,data,Ordinary.put]

private theorem prepare (start : Ready s o c) (a : Source) :
    ∃ t v, Progress o s t c c [] ∧ a.Made r o t.heap v ∧
      Runs (stageDispatch r) s.heap (a.make r) t.heap (.ok v) := by
  cases a with
  | direct x => exact ⟨s,x,start.same,rfl,.done⟩
  | function name n op =>
    let fn : ObjectId := ⟨s.next⟩
    let t : State := ⟨initialized s.heap r fn op r.functionProto n name name,s.next+1⟩
    have vacant : s.heap.objects fn = none := start.clear _ (Nat.le_refl _)
    have other (j : ObjectId) (diff : j ≠ fn) : t.heap.objects j = s.heap.objects j := by
      simp only [t,initialized,Heap.get_other _ _ _ _ diff]
    have ne : fn ≠ o := by
      intro eq; rw [eq,start.live] at vacant; contradiction
    have mid : Ready t o c :=
      ⟨(other _ ne.symm).trans start.live,start.shape,start.clear.advance _ _ _ _⟩
    refine ⟨t,.object fn,
      ⟨mid,?_,rfl,rfl,rfl,rfl,rfl,by simp,fun _ _ => rfl⟩,⟨fn,rfl,ne,Heap.get_set _ _ _⟩,?_⟩
    · intro j z _ found
      have diff : j ≠ fn := by intro eq; rw [eq,vacant] at found; contradiction
      exact (other _ diff).trans found
    · exact Runs.bind_normal (k := fun f => .done (Value.object f))
        (unnamed_function r s.heap fn op r.functionProto n name vacant) .done

private theorem fill (start : Ready s o c) (made : x.source.Made r o s.heap v)
    (distinct : (x.keys r).Nodup) (empty : ∀ k ∈ x.keys r, c.base.own k = none) :
    ∃ u e, Progress o s u c e (x.keys r) ∧ x.Holds r o u.heap e ∧
      Runs (stageDispatch r) s.heap (x.put r o v) u.heap (.ok ()) := by
  obtain ⟨t,d,first,assigned,desc⟩ := write (r := r) start (toKey r x.name) v
    x.writable x.configurable (empty _ (List.mem_map.mpr ⟨_,.head _,rfl⟩))
  cases alias : x.aliasGMT with
  | false =>
    refine ⟨t,d,?_,⟨v,made.keep first.kept,desc,by simp [alias]⟩,?_⟩
    · simpa [Row.keys,Row.names,alias] using first
    · simp only [Row.put,alias,Bool.false_eq_true,ite_false,bind_eq,pure,end_eq]
      exact assigned
  | true =>
    have hs : x.keys r = [toKey r x.name,key "toGMTString"] := by
      simp only [Row.keys,Row.names,alias,ite_true]; rfl
    rw [hs] at distinct empty ⊢
    have ne : toKey r x.name ≠ key "toGMTString" := by simpa using distinct
    have gap := (first.untouched (key "toGMTString") (by simpa using ne.symm)).trans
      (empty _ (.tail _ (.head _)))
    obtain ⟨u,e,second,commit,aliasDesc⟩ :=
      write (r := r) first.ready _ v true true gap
    refine ⟨u,e,first.trans second,⟨v,(made.keep first.kept).keep second.kept,
      (second.untouched _ (by simpa using ne)).trans desc,fun _ => aliasDesc⟩,?_⟩
    simp only [Row.put,alias,ite_true,bind_eq]
    exact Runs.bind_normal (k := fun _ => installData o (key "toGMTString") v) assigned commit

theorem install_rows (r : Realm) (xs : List Row) (start : Ready s o c)
    (distinct : (keys r xs).Nodup) (empty : ∀ k ∈ keys r xs, c.base.own k = none) :
    ∃ t d, Progress o s t c d (keys r xs) ∧ (∀ x ∈ xs, x.Holds r o t.heap d) ∧
      Runs (stageDispatch r) s.heap (rowsProgram r o xs) t.heap (.ok ()) := by
  induction xs generalizing s c with
  | nil => exact ⟨s,c,start.same,by simp,.done⟩
  | cons x xs ih =>
    have pieces : keys r (x::xs) = x.keys r ++ keys r xs := List.flatMap_cons
    rw [pieces] at distinct empty ⊢
    obtain ⟨first,rest,disjoint⟩ := List.nodup_append.mp distinct
    obtain ⟨t,v,prep,made,startFn⟩ := prepare (r := r) start x.source
    obtain ⟨u,d,step,holds,body⟩ := fill prep.ready made first
      (fun k mem => empty _ (List.mem_append_left _ mem))
    have ne (k) (left : k ∈ x.keys r) (right : k ∈ keys r xs) : False :=
      disjoint k left k right rfl
    have vacant (k) (m : k ∈ keys r xs) : d.base.own k = none :=
      (step.untouched k (fun hx => ne k hx m)).trans (empty _ (List.mem_append_right _ m))
    obtain ⟨g,e,last,all,run⟩ := ih step.ready rest vacant
    refine ⟨g,e,(prep.trans step).trans last,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with eq|mem
      · subst y; exact last.holds holds ne
      · exact all y mem
    · refine Runs.bind_normal (k := fun z => Program.bind (x.put r o z)
        (fun _ => rowsProgram r o xs)) startFn ?_
      exact Runs.bind_normal (k := fun _ => rowsProgram r o xs) body run

end Ecma262.Runtime.DateAudit
