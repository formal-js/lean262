module

public import Ecma262.Runtime.MathAudit.Rows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MathAudit
open RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Target (r : Realm) (h : Heap) (c : Cell) : Prop where
  found : h.objects r.mathObject = some c
  flavor : c.flavor = .ordinary
  plain : c.typedArray = none
  ext : c.base.extensible = true
  proto : c.base.prototype = some r.objectProto
  notCall : c.callable = false
  notCtor : c.constructor = false

def Row.Holds (r : Realm) (h : Heap) (c : Cell) : Row → Prop
  | .constant name n => c.base.own (.str name) = some ⟨.data (.number n) false,false,false⟩
  | .tag => c.base.own (.sym r.tagSymbol) = some ⟨.data (.string (lit "Math")) false,false,true⟩
  | .method name len op => ∃ fn, fn ≠ r.mathObject ∧
    c.base.own (.str name) = some ⟨.data (.object fn) true,false,true⟩ ∧
    h.objects fn = some (builtFunction r op r.functionProto len name name)

/-- Complete property table and the actual target of each method. The order
records ordinary property creation, before OwnPropertyKeys separates Symbols. -/
structure Installed (r : Realm) (h : Heap) : Prop where
  object : ∃ c, Target r h c ∧ c.base.order = rows.map (Row.key r) ∧
    ∀ x ∈ rows, Row.Holds r h c x

variable {r : Realm} {s t u : State} {c d e : Cell} {h g : Heap}

private def Kept (r : Realm) (h g : Heap) : Prop :=
  ∀ j v, j ≠ r.mathObject → h.objects j = some v → g.objects j = some v

private theorem Row.Holds.keep {x : Row} (hx : Row.Holds r h c x)
    (same : d.base.own (x.key r) = c.base.own (x.key r)) (kept : Kept r h g) :
    Row.Holds r g d x := by
  cases x with
  | constant | tag => exact same.trans hx
  | method =>
    obtain ⟨fn,ne,desc,live⟩ := hx
    exact ⟨fn,ne,same.trans desc,kept _ _ ne live⟩

theorem Installed.kept (p : Installed r h)
    (kept : ∀ j z, h.objects j = some z → g.objects j = some z) : Installed r g := by
  obtain ⟨c,target,order,all⟩ := p.object
  exact ⟨c,{target with found := kept _ _ target.found},order,
    fun x hx => (all x hx).keep rfl (fun _ _ _ live => kept _ _ live)⟩

private structure Reserve (r : Realm) (s t : State) : Prop where
  next : s.next ≤ t.next
  low : ∀ j : ObjectId, j.id < s.next → j ≠ r.mathObject → t.heap.objects j = s.heap.objects j

private structure Progress (r : Realm) (s t : State) (c d : Cell) (xs : List Row) : Prop where
  run : Runs (stageDispatch r) s.heap (execute r (xs.map (Row.step r))) t.heap (.ok ())
  target : Target r t.heap d
  clear : Clear t
  holds : ∀ x ∈ xs, Row.Holds r t.heap d x
  order : d.base.order = c.base.order ++ xs.map (Row.key r)
  unchanged : ∀ k ∉ xs.map (Row.key r), d.base.own k = c.base.own k
  kept : Kept r s.heap t.heap
  reserve : Reserve r s t
  counts : t.heap.randomCounts = s.heap.randomCounts

private theorem write_one (x : Row) (v : Value) (w cfg : Bool)
    (start : Target r t.heap c) (free : Clear t) (empty : c.base.own (x.key r) = none)
    (run : Runs (stageDispatch r) s.heap ((x.step r).action r)
      (t.heap.set r.mathObject (data c (x.key r) v w cfg)) (.ok ()))
    (holds : Row.Holds r (t.heap.set r.mathObject (data c (x.key r) v w cfg))
      (data c (x.key r) v w cfg) x)
    (kept : Kept r s.heap t.heap) (reserve : Reserve r s t) (counts : t.heap.randomCounts = s.heap.randomCounts) :
    ∃ u d, Progress r s u c d [x] := by
  let d := data c (x.key r) v w cfg
  have fresh : x.key r ∉ c.base.order := by
    intro mem
    have := (c.base.domain _).mp mem
    simp [empty] at this
  refine ⟨⟨_,t.next⟩,d,?_,⟨Heap.get_set t.heap r.mathObject d,start.flavor,start.plain,start.ext,
    start.proto,start.notCall,start.notCtor⟩,free.preserves _ _ _ start.found,?_,?_,?_,?_,?_,counts⟩
  · simp only [List.map_cons,List.map_nil,execute,end_eq]
    exact run
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact holds
  · simp [d,data,Ordinary.put,fresh]
  · intro k hk
    have ne : k ≠ x.key r := by simpa using hk
    simp [d,data,Ordinary.put,ne]
  · intro j z ne live
    exact (Heap.get_other _ _ _ _ ne).trans (kept _ _ ne live)
  · exact ⟨reserve.next,fun j low ne =>
      (Heap.get_other _ _ _ _ ne).trans (reserve.low j low ne)⟩

private theorem one (x : Row) (start : Target r s.heap c)
    (free : Clear s) (empty : c.base.own (x.key r) = none) :
    ∃ t d, Progress r s t c d [x] := by
  have ordinary : OrdinaryTarget c := ⟨start.ext,.inl ⟨.inl start.flavor,start.plain⟩⟩
  have kept : Kept r s.heap s.heap := fun _ _ _ live => live
  cases x with
  | constant name n =>
    refine write_one _ (.number n) false false start free empty
      (add_data _ _ _ _ _ _ _ _ start.found ordinary empty) ?_ kept ⟨Nat.le_refl _, fun _ _ _ => rfl⟩ rfl
    simp [Row.Holds,Row.key,Row.name,toKey,data,Ordinary.put]
  | tag =>
    refine write_one _ (.string (lit "Math")) false true start free empty
      (add_data _ _ _ _ _ _ _ _ start.found ordinary empty) ?_ kept ⟨Nat.le_refl _, fun _ _ _ => rfl⟩ rfl
    simp [Row.Holds,Row.key,Row.name,toKey,data,Ordinary.put]
  | method name len op =>
    let fn : ObjectId := ⟨s.next⟩
    let t : State := ⟨initialized s.heap r fn op r.functionProto len name name,s.next+1⟩
    have fresh : s.heap.objects fn = none := free _ (Nat.le_refl _)
    have ne : fn ≠ r.mathObject := by
      intro eq
      rw [eq,start.found] at fresh
      contradiction
    have other (j : ObjectId) (diff : j ≠ fn) : t.heap.objects j = s.heap.objects j := by
      simp only [t,initialized,Heap.get_other _ _ _ _ diff]
    have mid : Target r t.heap c := {start with found := (other _ ne.symm).trans start.found}
    refine write_one _ (.object fn) true true mid (free.advance r op len name) empty ?_ ?_ ?_ ?_ rfl
    · exact Runs.bind_normal (k := fun f => installData r.mathObject (.str name) (.object f) true true)
        (unnamed_function r s.heap fn op r.functionProto len name fresh)
        (add_data r t.heap _ _ _ _ _ _ mid.found ordinary empty)
    · refine ⟨fn,ne,?_,?_⟩
      · simp [Row.key,Row.name,toKey,data,Ordinary.put]
      · rw [Heap.get_other _ _ _ _ ne]
        exact Heap.get_set _ _ _
    · intro j z _ live
      have diff : j ≠ fn := by
        intro eq
        rw [eq,fresh] at live
        contradiction
      exact (other _ diff).trans live
    · refine ⟨Nat.le_succ _,?_⟩
      intro j low _
      exact other _ (fun eq => Nat.lt_irrefl _ (show fn.id < s.next from eq ▸ low))

private theorem table (xs : List Row) (start : Target r s.heap c)
    (free : Clear s) (empty : ∀ k ∈ xs.map (Row.key r), c.base.own k = none)
    (unique : (xs.map (Row.key r)).Nodup) :
    ∃ t d, Progress r s t c d xs := by
  induction xs generalizing s c with
  | nil =>
    exact ⟨s,c,.done,start,free,by simp,by simp,fun _ _ => rfl,fun _ _ _ h => h,⟨Nat.le_refl _,fun _ _ _ => rfl⟩,rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at unique empty
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨t,d,hd⟩ := one x start free (empty _ (.head _))
    have openKeys (k) (m : k ∈ xs.map (Row.key r)) : d.base.own k = none := by
      have ne : k ≠ x.key r := fun eq => fresh (eq ▸ m)
      exact (hd.unchanged _ (by simpa using ne)).trans (empty _ (.tail _ m))
    obtain ⟨u,e,he⟩ := ih hd.target hd.clear openKeys rest
    refine ⟨u,e,?_,he.target,he.clear,?_,?_,?_,?_,?_,he.counts.trans hd.counts⟩
    · have run := hd.run
      simp only [List.map_cons,List.map_nil,execute,end_eq] at run
      exact Runs.bind_normal (k := fun _ => execute r (xs.map (Row.step r))) run he.run
    · intro y hy
      rcases List.mem_cons.mp hy with eq | mem
      · subst y
        exact (hd.holds _ (.head _)).keep (he.unchanged _ fresh) he.kept
      · exact he.holds y mem
    · simp [he.order,hd.order]
    · intro k hk
      simp only [List.map_cons,List.mem_cons,not_or] at hk
      exact (he.unchanged k hk.2).trans (hd.unchanged k (by simpa using hk.1))
    · exact fun _ _ ne live => he.kept _ _ ne (hd.kept _ _ ne live)
    · exact ⟨Nat.le_trans hd.reserve.next he.reserve.next,fun j low ne =>
        (he.reserve.low j (Nat.lt_of_lt_of_le low hd.reserve.next) ne).trans
          (hd.reserve.low j low ne)⟩

/-- The real installer runs from any heap with the designated intrinsic
and a tail of object identities free. Installation does not sample random. -/
theorem install (r : Realm) (h : Heap) (next : Nat)
    (vacant : h.objects r.mathObject = none) (bound : r.mathObject.id < next)
    (free : Clear ⟨h,next⟩) :
    ∃ g, Runs (stageDispatch r) h (installMath r) g (.ok ()) ∧ Installed r g ∧
      g.randomCounts = h.randomCounts ∧
      (∀ j z, h.objects j = some z → g.objects j = some z) ∧
      (∀ j : ObjectId, j.id < next → j ≠ r.mathObject → g.objects j = h.objects j) ∧
      ∃ k, next ≤ k ∧ Clear ⟨g,k⟩ := by
  let s : State := ⟨h.set r.mathObject (mathCell r),next⟩
  have clear : Clear s := by
    intro j high
    have ne : j ≠ r.mathObject := fun eq => Nat.not_le.mpr bound (eq ▸ high)
    exact (Heap.get_other _ _ _ _ ne).trans (free j high)
  have start : Target r s.heap (mathCell r) := ⟨Heap.get_set _ _ _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,d,built⟩ := table rows start clear (fun _ _ => rfl) (distinct r)
  refine ⟨t.heap,?_,⟨d,built.target,built.order,built.holds⟩,built.counts,?_,?_,t.next,built.reserve.next,built.clear⟩
  · rw [installer]
    refine Runs.bind_normal (a := ()) (k := fun _ => execute r (rows.map (Row.step r))) ?_ built.run
    exact .step (.intrinsic vacant) .done
  · intro j z live
    have ne : j ≠ r.mathObject := by
      intro eq
      rw [eq,vacant] at live
      contradiction
    exact built.kept _ _ ne ((Heap.get_other _ _ _ _ ne).trans live)
  · exact fun j low ne => (built.reserve.low j low ne).trans (Heap.get_other _ _ _ _ ne)

end Ecma262.Runtime.MathAudit
