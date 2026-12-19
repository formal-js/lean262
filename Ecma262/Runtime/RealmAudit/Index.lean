module

public import Ecma262.Runtime.RealmAudit.Index.Plan

@[expose] public section

namespace Ecma262.Runtime.RealmAudit.Index
open StandardObjects RealmStages
set_option maxRecDepth 8192

variable {r : Realm}

/-- Compose the proved rules over the source segment. Matching the
actual binds, branches and loops avoids a separate table of commands. -/
local macro "plan_steps" : tactic => `(tactic|
  (repeat' first
    | intro x
    | with_reducible apply Plan.seq
    | with_reducible apply Plan.actions
    | with_reducible apply Plan.point
    | with_reducible apply Plan.make
    | with_reducible apply Plan.lookup
    | with_reducible apply Plan.newObject
    | with_reducible apply Plan.enumerated
    | with_reducible apply Plan.restrict
    | with_reducible apply Plan.entering
    | with_reducible apply Plan.environment
    | with_reducible apply Plan.loops
    | with_reducible apply Plan.cond
    | split))

def collectionsPlan (r : Realm) : Plan (collections r) := by
  simp only [collections,disposal,mapSegment,setSegment]
  plan_steps

def assemblyPlan (r : Realm) (ld : Bool) (extra : LegacyBuiltins) :
    Plan (remaining r ld extra) := by
  simp only [remaining,arrayPart,arrayUnscopablesPart,arrayBufferPart,typedArraysPart,
    typedConstructorPart,dataViewPart,atomicsPart,regExpPart,stringPart,jsonPart,booleanPart,
    symbolPart,numberPart,bigIntPart,mathPart,datePart,Segment.intrinsic,Segment.named,
    Segment.put,Segment.accessor,Segment.tag,Segment.single,Segment.methods]
  plan_steps

def globalPlan (r : Realm) : Plan (startup r {} .concurrent) := by
  simp only [startup,bindings,globalValuesPart,Segment.intrinsic,Segment.put,Segment.single]
  plan_steps

def plan (r : Realm) : Plan (rest r r.browser r.browser false {} true) :=
  Plan.seq (Plan.actions (throughWeak r r.browser r.browser true))
    fun _ => Plan.seq (collectionsPlan r) fun _ => assemblyPlan r false {}

def evaluate (r : Realm) (s : State) : Option Report :=
  ((plan r).run (start s)).bind fun (_,a) =>
    ((globalPlan r).run a).map fun (_,b) => report r (state a).heap (state b).heap defaults

theorem evaluate_eq (r : Realm) (s : State) :
    evaluate r s = RealmAudit.inspect r s := by
  have core := (plan r).agree (start s)
  rw [start_eq] at core
  unfold evaluate RealmAudit.inspect checkpoints runRest
  rw [← core]
  cases (plan r).run (start s) with
  | none => rfl
  | some x =>
    obtain ⟨_,a⟩ := x
    simp only [Option.map_some,unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (globalPlan r).agree]
    cases (globalPlan r).run a <;> rfl


theorem owners_eq {h : Heap} (ok : AllOwned r h) (xs : List ObjectId) :
    owners r h xs = xs.map (fun _ => some r) := by
  apply List.map_inj_left.mpr
  intro o _
  cases atO : h.objects o with
  | none => rfl
  | some c =>
    dsimp
    split
    · exact ok _ _ atO (by assumption)
    · rfl

def verifyDefault (r : Realm) (s : State) : Bool :=
  ((plan r).run (start s)).any fun (_,a) =>
    ((globalPlan r).run a).any fun (_,b) =>
      a.eligible && b.eligible && b.registered &&
        verify r (state a).heap (state b).heap defaults

/-- An accepted run and the ownership invariant at the earlier error
checkpoint give the full certificate, including owner and environment
equalities for the underlying unindexed heaps. -/
theorem certificate {s : State} (startOwned : AllOwned r s.heap)
    (ok : verifyDefault r s = true) :
    RealmAudit.inspect r s = some (expected r defaults) := by
  have good : Ready r s.heap (start s) := by
    unfold Ready
    rw [start_eq]
    exact ⟨fun _ => startOwned,(fun bad => by contradiction),rfl,rfl⟩
  rw [← evaluate_eq]
  unfold verifyDefault at ok
  unfold evaluate
  cases core : (plan r).run (start s) with
  | none => simp [core] at ok
  | some pair =>
    obtain ⟨x,a⟩ := pair
    have ga := (plan r).safe _ _ _ good core
    cases gl : (globalPlan r).run a with
    | none => simp [core,gl] at ok
    | some pair =>
      obtain ⟨y,b⟩ := pair
      have gb := (globalPlan r).safe _ _ _ ga gl
      simp only [core,gl,Option.any_some,Bool.and_eq_true_iff] at ok
      obtain ⟨⟨⟨valid,valid'⟩,registered⟩,checked⟩ := ok
      simp only [Option.bind_some,gl,Option.map_some,report,expected,checked,
        owners_eq (ga.1 valid),owners_eq (gb.1 valid'),gb.2.1 registered]

/-- Expose the first step list. The sorting proof for the iterator
methods can then be used before reducing the execution. -/
theorem plan_run (r : Realm) (s : View) :
    (plan r).run s =
      (execAll r s (throughWeak r r.browser r.browser true)).bind fun t =>
        ((collectionsPlan r).run t).bind fun (_,u) =>
          (assemblyPlan r false {}).run u := by
  change (((execAll r s _).map ((),·)).bind _) = _
  cases execAll r s (throughWeak r r.browser r.browser true) <;> rfl

end Ecma262.Runtime.RealmAudit.Index
