module

public import Ecma262.Runtime.DateAudit.Progress

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open RealmStages StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Includes the prototype's absence of [[DateValue]]. The property table
lists all mandatory methods, the symbol and the selected legacy methods. -/
structure Installed (r : Realm) (h : Heap) (alias getter setter : Bool) : Prop where
  ctor : ∃ c, h.objects r.dateConstructor = some c ∧ c.flavor = .builtin .dateCtor ∧
    c.base.prototype = some r.functionProto ∧
    (∀ x ∈ ctorRows r, x.Holds r r.dateConstructor h c)
  object : ∃ p, h.objects r.dateProto = some p ∧ p.flavor = .ordinary ∧ p.typedArray = none ∧
    p.dateValue = none ∧ p.base.prototype = some r.objectProto ∧ p.base.extensible = true ∧
    p.base.order = keys r (rows r alias getter setter) ∧
    (∀ x ∈ rows r alias getter setter, x.Holds r r.dateProto h p)

theorem install (r : Realm) (h : Heap) (next : Nat)
    (legacy : Bool) (extra : LegacyBuiltins)
    (ne : r.dateProto ≠ r.dateConstructor)
    (vacantC : h.objects r.dateConstructor = none) (vacantP : h.objects r.dateProto = none)
    (belowC : r.dateConstructor.id < next) (belowP : r.dateProto.id < next)
    (free : Clear ⟨h,next⟩) :
    ∃ g, Runs (stageDispatch r) h (installDate r legacy extra) g (.ok ()) ∧
      Installed r g (legacy || extra.toGMTString) (legacy || extra.getYear)
        (legacy || extra.setYear) := by
  let create : Entry := .function r.dateConstructor .dateCtor r.functionProto 7 (lit "Date")
  let constructor := create.cell r
  let before := create.writes r h
  let s : State := ⟨before.set r.dateProto (prototype r),next⟩
  have empty : before.objects r.dateProto = none := (create.other r h ne).trans vacantP
  have clear : Clear s := by
    intro j high
    have diffP : j ≠ r.dateProto := fun eq => Nat.not_le.mpr belowP (eq ▸ high)
    have diffC : j ≠ r.dateConstructor := fun eq => Nat.not_le.mpr belowC (eq ▸ high)
    exact (Heap.get_other _ _ _ _ diffP).trans ((create.other r h diffC).trans (free j high))
  have start : Ready s r.dateConstructor constructor :=
    ⟨(Heap.get_other _ _ _ _ ne.symm).trans (create.at_id _ _),⟨rfl,.inr ⟨_,rfl⟩⟩,clear⟩
  have nodup : (keys r (ctorRows r)).Nodup := by rw [ctor_keys]; decide +kernel
  have unused (k) (mem : k ∈ keys r (ctorRows r)) : constructor.base.own k = none := by
    rw [ctor_keys] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨t,c,ctor,statics,runC⟩ := install_rows r (ctorRows r) start nodup unused
  have proto : Ready t r.dateProto (prototype r) :=
    ⟨ctor.kept _ _ ne (Heap.get_set _ _ _),⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩,ctor.ready.clear⟩
  obtain ⟨u,p,progress,methods,runP⟩ := install_rows r _ proto
    (distinct_rows r (legacy || extra.toGMTString) (legacy || extra.getYear)
      (legacy || extra.setYear)) (fun _ _ => rfl)
  refine ⟨u.heap,?_,⟨⟨c,progress.kept _ _ ne.symm ctor.ready.live,ctor.flavor,ctor.proto,?_⟩,
    ⟨p,progress.ready.live,progress.flavor,progress.typed,progress.date,progress.proto,
      progress.ext,progress.order,methods⟩⟩⟩
  · rw [installer]
    simp only [bind_eq]
    refine Runs.bind_normal (a := ()) (create.success r h vacantC) ?_
    refine Runs.bind_normal (a := ()) (h' := s.heap) (.step (.intrinsic empty) .done) ?_
    exact Runs.bind_normal (k := fun _ => rowsProgram r r.dateProto _) runC runP
  · intro x mem
    obtain ⟨v,made,desc,alias⟩ := statics x mem
    refine ⟨v,?_,desc,alias⟩
    cases src : x.source with
    | direct => rw [src] at made; exact made
    | function name len code =>
      rw [src] at made
      obtain ⟨j,eq,neq,present⟩ := made
      have diff : j ≠ r.dateProto := by
        intro same
        rw [same,proto.live] at present
        have impossible := congrArg Cell.flavor (Option.some.inj present)
        change Flavor.ordinary = .builtin code at impossible
        contradiction
      exact ⟨j,eq,neq,progress.kept _ _ diff present⟩

end Ecma262.Runtime.DateAudit
