module

public import Ecma262.Runtime.RealmStages.Global

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout
set_option maxRecDepth 8192

def stage (r : Realm) : Program Unit := do
  registerKeys r
  batch r (initial r)
  installErrors r

/-- This factorization is an equality of runtime programs, preserving
all continuations and commands including those that may fail. -/
theorem factor_at_errors (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    createCoreIntrinsics r lp la ld extra wr =
      Program.bind (stage r) (fun _ => afterErrors r lp la ld extra wr) := by
  rw [factor]
  simp only [stage,populate,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]

theorem stage_success (p : Policies) (base : Nat) (h h₁ : Heap) (i : Nat)
    (opening : Runs (stageDispatch (realm p base)) h (registerKeys (realm p base)) h₁ (.ok ()))
    (empty : ∀ o : ObjectId, base < o.id → o.id < base + 129 → h₁.objects o = none)
    (high : base + 129 ≤ i) (space : Unused h₁ i 2) :
    let r := realm p base
    Runs (stageDispatch r) h (stage r) (throughErrors r h₁ i) (.ok ()) := by
  intro r
  exact Runs.bind_normal opening (Runs.bind_normal (batch_success _ _ _ (ready p base h₁ empty))
    (errors_success p base h₁ i high space))


def throughWeakProgram (r : Realm) (lp la wr : Bool) : Program Unit :=
  Program.bind (stage r) (fun _ => execute r (throughWeak r lp la wr))

theorem factor_at_weak (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    createCoreIntrinsics r lp la ld extra wr =
      Program.bind (throughWeakProgram r lp la wr) (fun _ => afterWeak r ld extra) := by
  rw [factor_at_errors,tables_factor,throughWeakProgram,Program.bind_assoc]

/-- A checked allocation frontier supplies the exact heap, the derivation,
and the invariant for continuing with subsequent groups of built-ins. -/
theorem tables_success (r : Realm) (h h₁ : Heap) (i next : Nat) (lp la wr : Bool)
    (start : Runs (stageDispatch r) h (stage r) (throughErrors r h₁ i) (.ok ()))
    (clear : Clear (fromErrors r h₁ i))
    (ok : (checkAll r (fromErrors r h₁ i) (throughWeak r lp la wr)).map State.next = some next) :
    ∃ t : State, t.next = next ∧ Clear t ∧
      Runs (stageDispatch r) h (throughWeakProgram r lp la wr) t.heap (.ok ()) := by
  cases checked : checkAll r (fromErrors r h₁ i) (throughWeak r lp la wr) with
  | none => rw [checked] at ok; contradiction
  | some t =>
    rw [checked] at ok
    exact ⟨t,Option.some.inj ok,checkAll_clear r _ _ _ clear checked,
      Runs.bind_normal (k := fun _ => execute r (throughWeak r lp la wr)) start
        (checkAll_sound r _ _ _ clear checked)⟩


def throughCollections (r : Realm) (lp la wr : Bool) : Program Unit :=
  Program.bind (throughWeakProgram r lp la wr) (fun _ => (collections r).program)

theorem factor_at_collections (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    createCoreIntrinsics r lp la ld extra wr =
      Program.bind (throughCollections r lp la wr) (fun _ => afterCollections r ld extra) := by
  rw [factor_at_weak,collection_factor,throughCollections,Program.bind_assoc]

/-- Starting after the error family, check each anonymous allocation,
named intrinsic, property definition and alias lookup through the final
restricted accessors on Function.prototype. -/
def rest (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    Segment r Unit := do
  Segment.steps r (throughWeak r lp la wr)
  collections r
  remaining r ld extra

theorem factor_rest (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    createCoreIntrinsics r lp la ld extra wr =
      Program.bind (stage r) (fun _ => (rest r lp la ld extra wr).program) := by
  rw [factor_at_errors,tables_factor,collection_factor]
  simp only [rest,Segment.bind_program,Segment.steps_program,remaining_eq]

def runRest (r : Realm) (s : State) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :=
  ((rest r lp la ld extra wr).search s).map Prod.snd

theorem core_success (r : Realm) (s : State) (h : Heap)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool)
    (ok : runRest r s lp la ld extra wr = some t) :
    Clear t ∧ Runs (stageDispatch r) h (createCoreIntrinsics r lp la ld extra wr) t.heap (.ok ()) := by
  obtain ⟨⟨_,u⟩,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨free,run⟩ := (rest r lp la ld extra wr).sound s u () clear found
  rw [factor_rest]
  exact ⟨free,Runs.bind_normal (k := fun _ => (rest r lp la ld extra wr).program) start run⟩

theorem core_address (r : Realm) (s : State) (h : Heap)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool)
    (ok : (runRest r s lp la ld extra wr).map State.next = some i) :
    ∃ t : State, t.next = i ∧ Clear t ∧
      Runs (stageDispatch r) h (createCoreIntrinsics r lp la ld extra wr) t.heap (.ok ()) := by
  obtain ⟨t,found,eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨t,eq,core_success r s h start clear lp la ld extra wr found⟩

/-- The default host creates an ordinary global and uses it as the this
value. Preserve both checkpoints, before and after the global bindings. -/
def checkpoints (r : Realm) (s : State) (extra : LegacyBuiltins) (access : SharedAccess) :
    Option (State × State) := do
  let intrinsic ← runRest r s r.browser r.browser false extra true
  let (_,final) ← (startup r extra access).search intrinsic
  return (intrinsic,final)

structure Bootstrapped (r : Realm) (h : Heap) (extra : LegacyBuiltins) (access : SharedAccess)
    (intrinsic final : State) : Prop where
  clear : Clear intrinsic
  free : Clear final
  core : Runs (stageDispatch r) h
    (createCoreIntrinsics r r.browser r.browser false extra true) intrinsic.heap (.ok ())
  run : Runs (stageDispatch r) h
    (initializeHostDefinedRealm r {legacyBuiltins := extra,sharedAccess := access}) final.heap (.ok ())

theorem bootstrap (r : Realm) (s : State) (h : Heap)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (extra : LegacyBuiltins) (access : SharedAccess)
    (ok : checkpoints r s extra access = some (intrinsic,final)) :
    Bootstrapped r h extra access intrinsic final := by
  simp only [checkpoints,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨m,ready,⟨u,t⟩,complete,eq⟩ := ok
  cases eq
  obtain ⟨safe,core⟩ := core_success r s h start clear _ _ _ _ _ ready
  obtain ⟨free,tail⟩ := (startup r extra access).sound _ _ u safe complete
  refine ⟨safe,free,core,?_⟩
  rw [startup_eq r false false false true extra access,Bool.or_false]
  exact Runs.bind_normal (k := fun _ => (startup r extra access).program) core tail

theorem bootstrap_addresses (r : Realm) (s : State) (h : Heap)
    (start : Runs (stageDispatch r) h (stage r) s.heap (.ok ())) (clear : Clear s)
    (extra : LegacyBuiltins) (access : SharedAccess)
    (ok : (checkpoints r s extra access).map (fun (a,b) => (a.next,b.next)) = some (i,j)) :
    ∃ a b : State, a.next = i ∧ b.next = j ∧ Bootstrapped r h extra access a b := by
  obtain ⟨⟨a,b⟩,ready,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact ⟨a,b,rfl,rfl,bootstrap r s h start clear extra access ready⟩

end Ecma262.Runtime.RealmStages
