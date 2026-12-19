module

public import Ecma262.Runtime.RealmAudit.Graph
public import Ecma262.Runtime.RealmStages

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
A positive certificate for the standard-object postcondition. The finite
checks concern the actual heap snapshots returned by the initializer.
There is no finite-path assumption on Initial, no comparison of host
functions and no required equality decision on heaps.
-/

namespace Ecma262.Runtime.RealmAudit
open StandardObjects

def verify (r : Realm) (h g : Heap) (opts : Options) : Bool :=
  graphTest r h opts && intrinsicsTest r h && propertiesTest r h opts &&
  linksTest r h && globalsTest r g opts && legacyTest r h opts && independentTest r h opts

structure Report where
  passed : Bool
  coreOwners : List (Option Realm)
  legacyOwners : List (Option Realm)
  env : Option Environment

def report (r : Realm) (h g : Heap) (opts : Options) : Report :=
  ⟨verify r h g opts, owners r h addresses,
   owners r g ((legacyGlobals r opts).map Prod.snd), g.envs r.globalEnv⟩

def expected (r : Realm) (opts : Options) : Report :=
  ⟨true,addresses.map (fun _ => some r),
   ((legacyGlobals r opts).map Prod.snd).map (fun _ => some r),
   some (.global (.create r.globalObject r.globalObject))⟩

theorem report_sound {r : Realm} {before h g : Heap} {opts : Options}
    (empty : ∀ o, before.objects o = none)
    (injective : ∀ i j, Intrinsic.get r i = Intrinsic.get r j → i = j)
    (ok : report r h g opts = expected r opts) :
    InitialState r before h g r.globalObject opts := by
  simp only [report,expected,Report.mk.injEq,verify,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨graph,functions⟩,methods⟩,links⟩,globals⟩,legacy⟩,indep⟩,cs,gs,env⟩ := ok
  have core := owned cs
  exact {
    intrinsicIds := ⟨injective,fun i => present graph (.root i)⟩
    fresh := fun o path => ⟨empty o,present graph path⟩
    legacyFresh := fun item mem =>
      ⟨empty _,sound core (List.all_eq_true.mp legacy item mem)⟩
    functions := intrinsics_sound core functions
    methods := properties_sound core methods
    independent := distinct indep
    prototypes := links_sound links
    objectKinds := fun o path c found =>
      kind_sound _ core (reached graph path) found (checked graph path found).1
    defaultAttributes := fun o path c found => (checked graph path found).2.1
    prototypeDefaults := fun o path c found => (checked graph path found).2.2.2.1
    globalBindings := globals_sound (owned gs) env globals }

def defaults := options {} false false false

def inspect (r : Realm) (start : RealmStages.State) : Option Report :=
  (RealmStages.checkpoints r start {} .concurrent).map fun (a,b) =>
    report r a.heap b.heap defaults

open RealmStages in
theorem inspect_sound {r : Realm} {s : State} {h : Heap}
    (empty : ∀ o, h.objects o = none)
    (injective : ∀ i j, Intrinsic.get r i = Intrinsic.get r j → i = j)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (ok : inspect r s = some (expected r defaults)) :
    ∃ a b : State, Bootstrapped r h {} .concurrent a b ∧
      InitialState r h a.heap b.heap r.globalObject defaults := by
  obtain ⟨⟨a,b⟩,ready,eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨a,b,bootstrap r s h start clear _ _ ready,report_sound empty injective eq⟩


open RealmStages Segment

/-- Separate the intermediate state at which the global environment is
installed but none of the default global bindings have yet been added. -/
private theorem split_search {r : Realm} (p q : Segment r Unit) (s t : State)
    (found : (Segment.bind p (fun _ => q)).search s = some ((),t)) :
    ∃ u, p.search s = some ((),u) ∧ q.search u = some ((),t) := by
  change (p.search s >>= fun (_,u) => q.search u) = some ((),t) at found
  obtain ⟨⟨_,u⟩,one,two⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨u,one,two⟩

theorem initialized {r : Realm} {s a b : State} {h : Heap}
    (started : Bootstrapped r h {} .concurrent a b)
    (found : checkpoints r s {} .concurrent = some (a,b))
    (post : InitialState r h a.heap b.heap r.globalObject defaults) :
    ∃ ready, Initialized r {} false false false (stageDispatch r)
      h a.heap ready b.heap b.heap r.globalObject := by
  simp only [checkpoints,Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,⟨_,_⟩,complete,eq⟩ := found
  cases eq
  let alloc := intrinsic r r.globalObject (ordinaryWithSlots (some r.objectProto) [])
  let install := bindings r r.globalObject {} .concurrent
  obtain ⟨s₁,one,rest⟩ := split_search (enter r)
    (do alloc; globalEnvPart r; install; return ()) _ _ complete
  obtain ⟨s₂,two,rest⟩ := split_search alloc (do globalEnvPart r; install; return ()) _ _ rest
  obtain ⟨ready,three,rest⟩ := split_search (globalEnvPart r) (do install; return ()) _ _ rest
  obtain ⟨last,four,done⟩ := split_search install (Segment.done ()) _ _ rest
  change some ((),last) = some ((),_) at done
  cases done
  obtain ⟨clear₁,enterRun⟩ := (enter r).sound _ _ _ started.clear one
  obtain ⟨clear₂,allocRun⟩ := alloc.sound _ _ _ clear₁ two
  obtain ⟨clear₃,envRun⟩ := (globalEnvPart r).sound _ _ _ clear₂ three
  have run := (install.sound _ _ _ clear₃ four).2
  unfold install at run
  rw [bindings_eq] at run
  refine ⟨ready.heap,?_,?_,run,post,.done⟩
  · unfold core
    simp only [options,Bool.or_false]
    exact started.core
  · intro k last result tail
    have launch := Runs.bind_normal (k := fun _ => k r.globalObject) envRun tail
    have made := Runs.bind_normal (k := fun _ =>
      (globalEnvPart r).program.bind (fun _ => k r.globalObject)) allocRun launch
    have prep := Runs.bind_normal (k := fun _ => alloc.program.bind (fun _ =>
      (globalEnvPart r).program.bind (fun _ => k r.globalObject))) enterRun made
    unfold alloc intrinsic at prep
    rw [single_program] at prep
    simp only [enter,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
      Program.bind_assoc] at prep
    exact prep


theorem initialized_of_report {r : Realm} {s : State} {h : Heap}
    (empty : ∀ o, h.objects o = none)
    (injective : ∀ i j, Intrinsic.get r i = Intrinsic.get r j → i = j)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (ok : inspect r s = some (expected r defaults)) :
    ∃ a b : State, Bootstrapped r h {} .concurrent a b ∧
      ∃ ready, Initialized r {} false false false (stageDispatch r)
        h a.heap ready b.heap b.heap r.globalObject := by
  obtain ⟨⟨a,b⟩,ready,eq⟩ := Option.map_eq_some_iff.mp ok
  have runs := bootstrap r s h start clear _ _ ready
  exact ⟨a,b,runs,initialized runs ready (report_sound empty injective eq)⟩

end Ecma262.Runtime.RealmAudit
