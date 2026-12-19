import Checks.RealmAudit.Certificate
import Ecma262.Runtime.RealmStages
import Checks.RealmLayout

namespace Checks.RealmStages
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmLayout

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def registered (r : Realm) : Heap := after empty (wellKnownSymbols r)
def allocated (r : Realm) : Heap := build r (registered r) (initial r)

theorem registration (p : Policies) (base : Nat) :
    let r := realm p base
    Runs (stageDispatch r) empty (registerKeys r) (registered r) (.ok ()) :=
  (two_realms_share_symbols _ p p base base).1

/-- Empty heap through the first 37 fresh objects of CreateIntrinsics,
with every final cell observable, every unallocated address still free,
and the entire well-known symbol table preserved by the object writes. -/
theorem first_stage (p : Policies) (base : Nat) :
    let r := realm p base
    Runs (stageDispatch r) empty
      (Program.bind (registerKeys r) fun _ => batch r (initial r)) (allocated r) (.ok ()) ∧
    (initial r).length = 37 ∧
    (∀ e ∈ initial r, (allocated r).objects e.id = some (e.cell r)) ∧
    (∀ j ∉ (initial r).map Entry.id, (allocated r).objects j = none) ∧
    (allocated r).wellKnown = (registered r).wellKnown := by
  intro r
  refine ⟨Runs.bind_normal (registration p base) (batch_success _ _ _
    (ready p base _ (fun _ _ _ => rfl))),rfl,inside _ _ _ (distinct p base),?_,symbols _ _ _⟩
  intro j out
  exact outside _ (registered r) _ out

theorem restricted_function (p : Policies) (base : Nat) :
    let r := realm p base
    (allocated r).objects r.throwTypeError = some (frozen r) ∧
    (frozen r).base.extensible = false ∧
    (frozen r).base.order = [lengthKey,key "name"] ∧
    (frozen r).base.own lengthKey = some (StandardObjects.metadata (.number (.ofInt 0)) false) ∧
    (frozen r).base.own (key "name") = some (StandardObjects.metadata (.string JSString.empty) false) := by
  intro r
  exact ⟨(first_stage p base).2.2.1 (.restricted r.throwTypeError)
    (.tail _ (.tail _ (.head _))),rfl,rfl,rfl,rfl⟩

theorem core_of_populate (p : Policies) (base : Nat) (lp la ld wr : Bool)
    (extra : LegacyBuiltins) (h : Heap) (out : Outcome Unit) :
    let r := realm p base
    Runs (stageDispatch r) (allocated r) (populate r lp la ld extra wr) h out →
      Runs (stageDispatch r) empty (createCoreIntrinsics r lp la ld extra wr) h out := by
  intro r tail
  exact continue_core (registration p base) (fun _ _ _ => rfl) tail


def populatedErrors (r : Realm) (base : Nat) :=
  throughErrors r (registered r) (firstFree base)

theorem execution (p : Policies) (base : Nat) :
    let r := realm p base
    Runs (stageDispatch r) empty (stage r) (populatedErrors r base) (.ok ()) :=
  stage_success p base empty _ _ (registration p base) (fun _ _ _ => rfl)
    (by unfold firstFree; omega) (fun _ _ _ => rfl)

/-- The installer can continue with the next two unnamed identities
consumed. No named address outside this prefix has been claimed. -/
theorem free_after_errors (p : Policies) (base : Nat) :
    let r := realm p base
    (∀ o : ObjectId, firstFree base + 2 ≤ o.id → (populatedErrors r base).objects o = none) ∧
    (∀ o : ObjectId, o.id < firstFree base → o ∉ (initial r).map Entry.id →
      (populatedErrors r base).objects o = none) := by
  intro r
  constructor
  · intro o high
    have out := above p base o (by unfold firstFree at high; omega)
    exact through_outside p base (registered r) _ _ out (.inr high)
  · intro o low out
    exact through_outside p base (registered r) _ _ out (.inl low)

theorem populated_tables (p : Policies) (base : Nat) :
    let r := realm p base
    let i := firstFree base
    let h := populatedErrors r base
    h.objects (r.errorConstructor .base) = some (addMethod (linkedCtor r .base) i (lit "isError")) ∧
    h.objects (r.errorProto .base) = some (addMethod (linkedProto r .base) (i+1) (lit "toString")) ∧
    h.objects ⟨i⟩ = some (StandardObjects.builtFunction r .errorIsError r.functionProto 1
      (lit "isError") (lit "isError")) ∧
    h.objects ⟨i+1⟩ = some (StandardObjects.builtFunction r .errorString r.functionProto 0
      (lit "toString") (lit "toString")) := by
  intro r i h
  let h₁ := preparedErrors r (registered r)
  let h₂ := withStatic r h₁ i
  have low : (r.errorConstructor .base).id < i ∧ (r.errorProto .base).id < i := by
    change base + 23 < base + 1000 ∧ base + 103 < base + 1000
    omega
  have sep : r.errorProto .base ≠ r.errorConstructor .base := (error_distinct p base).2 _ (.head _)
  have linkedBase : Linked r h₁ .base := prepared_links p base _ _ (.head _)
  have proto : h₂.objects (r.errorProto .base) = some (linkedProto r .base) :=
    (methods_outside _ _ _ _ _ _ _ sep (.inl low.2)).trans linkedBase.2
  have outside := methods_outside r h₂ (r.errorProto .base) (linkedProto r .base) (i+1) errorMethods
  refine ⟨(outside _ sep.symm (.inl (by omega))).trans ?_,?_,?_,?_⟩
  · exact methods_target r h₁ _ _ i errorStatics linkedBase.1
  · exact methods_target r h₂ _ _ (i+1) errorMethods proto
  · have ne : (⟨i⟩ : ObjectId) ≠ r.errorProto .base := by
      intro eq
      have := low.2
      rw [← eq] at this
      exact Nat.lt_irrefl _ this
    exact (outside _ ne (.inl (Nat.lt_succ_self _))).trans
      (methods_observed r h₁ _ (linkedCtor r .base) i errorStatics (by simp [errorStatics])
        low.1 0 (lit "isError") 1 .errorIsError rfl).2
  · exact (methods_observed r h₂ (r.errorProto .base) (linkedProto r .base) (i+1) errorMethods
      (by simp [errorMethods]) (by omega) 0 (lit "toString") 0 .errorString rfl).2

theorem core_of_after_errors (p : Policies) (base : Nat) (lp la ld wr : Bool)
    (extra : LegacyBuiltins) (h : Heap) (out : Outcome Unit) :
    let r := realm p base
    Runs (stageDispatch r) (populatedErrors r base) (afterErrors r lp la ld extra wr) h out →
      Runs (stageDispatch r) empty (createCoreIntrinsics r lp la ld extra wr) h out := by
  intro r tail
  rw [factor_at_errors]
  exact Runs.bind_normal (execution p base) tail


set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

/-- Both standard legacy settings, as selected by the host browser flag.
Only the named layout and address counter are concrete. No mathematics
or host policy is evaluated while proving these installation steps. -/
theorem table_addresses (p : Policies) (legacy : Bool) :
    let r := realm p
    inspect r (fromErrors r (registered r) 1000) legacy legacy true =
      some (if legacy then 1118 else 1112,if legacy then 1163 else 1157,true) :=
  Checks.RealmAudit.Certificate.address p legacy

theorem standard_segments (p : Policies) :
    let r := realm p
    ∃ m t : State, m.next = (if p.browser then 1118 else 1112) ∧
      t.next = (if p.browser then 1163 else 1157) ∧ Clear m ∧ Clear t ∧ aliases r t.heap ∧
      Runs (stageDispatch r) empty (throughWeakProgram r p.browser p.browser true) m.heap (.ok ()) ∧
      Runs (stageDispatch r) m.heap (collections r).program t.heap (.ok ()) := by
  intro r
  obtain ⟨m,t,first,last,mc,tc,aliases,initialRun,collectionRun⟩ :=
    inspect_sound r (fromErrors r (registered r) 1000) p.browser p.browser true _ _
      (table_addresses p p.browser) (free_after_errors p 0).1
  exact ⟨m,t,first,last,mc,tc,aliases,Runs.bind_normal
    (k := fun _ => execute r (throughWeak r p.browser p.browser true))
    (execution p 0) initialRun,collectionRun⟩

theorem standard_tables (p : Policies) :
    let r := realm p
    ∃ t : State, t.next = (if p.browser then 1118 else 1112) ∧ Clear t ∧
      Runs (stageDispatch r) empty (throughWeakProgram r p.browser p.browser true) t.heap (.ok ()) := by
  intro r
  obtain ⟨m,_,first,_,mc,_,_,run,_⟩ := standard_segments p
  exact ⟨m,first,mc,run⟩

theorem standard_collections (p : Policies) :
    let r := realm p
    ∃ t : State, t.next = (if p.browser then 1163 else 1157) ∧ Clear t ∧ aliases r t.heap ∧
      Runs (stageDispatch r) empty (throughCollections r p.browser p.browser true) t.heap (.ok ()) := by
  intro r
  obtain ⟨_,t,_,last,_,tc,aliases,initialRun,collectionRun⟩ := standard_segments p
  exact ⟨t,last,tc,aliases,Runs.bind_normal (k := fun _ => (collections r).program)
    initialRun collectionRun⟩

/-- Any continuation derivation from the produced state lifts to
CreateIntrinsics itself, with no change of heap, result or dispatch. -/
theorem continue_after_weak (p : Policies) :
    let r := realm p
    ∃ t : State, t.next = (if p.browser then 1118 else 1112) ∧ Clear t ∧
      ∀ (ld : Bool) (extra : LegacyBuiltins) (h : Heap) (out : Outcome Unit),
        Runs (stageDispatch r) t.heap (afterWeak r ld extra) h out →
        Runs (stageDispatch r) empty (createCoreIntrinsics r p.browser p.browser ld extra true) h out := by
  intro r
  obtain ⟨t,next,clear,run⟩ := standard_tables p
  refine ⟨t,next,clear,?_⟩
  intro ld extra h out tail
  rw [factor_at_weak]
  exact Runs.bind_normal run tail

theorem continue_after_collections (p : Policies) :
    let r := realm p
    ∃ t : State, t.next = (if p.browser then 1163 else 1157) ∧ Clear t ∧ aliases r t.heap ∧
      ∀ (ld : Bool) (extra : LegacyBuiltins) (h : Heap) (out : Outcome Unit),
        Runs (stageDispatch r) t.heap (afterCollections r ld extra) h out →
        Runs (stageDispatch r) empty (createCoreIntrinsics r p.browser p.browser ld extra true) h out := by
  intro r
  obtain ⟨t,next,clear,alias,run⟩ := standard_collections p
  refine ⟨t,next,clear,alias,?_⟩
  intro ld extra h out tail
  rw [factor_at_collections]
  exact Runs.bind_normal run tail

set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

/-- The full checked installation includes the global bindings. The
allocator starts above every reserved identity and advances for each
anonymous function and for the Array unscopables object. -/
def addresses (p : Policies) : Option (Nat × Nat) :=
  let r := realm p
  (checkpoints r (fromErrors r (registered r) 1000) {} .concurrent).map
    fun (a,b) => (a.next,b.next)

theorem standard_addresses (p : Policies) :
    addresses {p with browser := false} = some (1471,1471) :=
  Checks.RealmAudit.Certificate.sizes {p with browser := false}

theorem browser_addresses (p : Policies) :
    addresses {p with browser := true} = some (1494,1494) :=
  Checks.RealmAudit.Certificate.sizes {p with browser := true}

def firstAfter (p : Policies) : Nat := if p.browser then 1494 else 1471

theorem full_addresses (p : Policies) :
    addresses p = some (firstAfter p,firstAfter p) := by
  cases browser : p.browser
  · have h := standard_addresses p
    rw [← browser] at h
    unfold firstAfter
    rw [browser]
    exact h
  · have h := browser_addresses p
    rw [← browser] at h
    unfold firstAfter
    rw [browser]
    exact h

/-- No assumed continuation. Both programs run from the empty heap, with
the same initial host policy and execution relation as the runner. -/
theorem bootstrap_default (p : Policies) :
    let r := realm p
    ∃ a b : State, a.next = firstAfter p ∧ b.next = firstAfter p ∧
      Bootstrapped r empty {} .concurrent a b := by
  intro r
  exact bootstrap_addresses r (fromErrors r (registered r) 1000) empty
    (execution p 0) (free_after_errors p 0).1 {} .concurrent (full_addresses p)

theorem create_core (p : Policies) :
    let r := realm p
    ∃ s : State, s.next = firstAfter p ∧ Clear s ∧
      Runs (stageDispatch r) empty
        (createCoreIntrinsics r p.browser p.browser) s.heap (.ok ()) := by
  obtain ⟨a,_,next,_,ok⟩ := bootstrap_default p
  exact ⟨a,next,ok.clear,ok.core⟩

theorem initialize_default (p : Policies) :
    let r := realm p
    ∃ s : State, s.next = firstAfter p ∧ Clear s ∧
      Runs (stageDispatch r) empty (initializeHostDefinedRealm r) s.heap (.ok ()) := by
  obtain ⟨_,b,_,next,ok⟩ := bootstrap_default p
  exact ⟨b,next,ok.free,ok.run⟩

end Checks.RealmStages
