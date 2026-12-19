import Ecma262.Runtime.ErrorAudit.Installation
import Ecma262.Runtime.RegExpPublic
import Ecma262.Runtime.BooleanAudit.Installation
import Ecma262.Runtime.ObjectPublic.Installation
import Ecma262.Runtime.FunctionPrototype.Installation
import Ecma262.Runtime.TypedCallbacks.Static
import Ecma262.Runtime.ArrayFrom.Installation
import Ecma262.Runtime.ArrayIteration.Installation
import Ecma262.Runtime.Flatten.Installation
import Ecma262.Runtime.DateAudit.Layout
import Ecma262.Runtime.SymbolAudit.Installation
import Ecma262.Runtime.BigIntAudit.Installation
import Ecma262.Runtime.NumberAudit.Installation
import Ecma262.Runtime.StringAudit.Layout
import Ecma262.Runtime.JSONAudit.Installation
import Ecma262.Runtime.AtomicsAudit.Installation
import Ecma262.Runtime.ProxyAudit.Installation
import Ecma262.Runtime.ReflectAuditInstallation
import Ecma262.Runtime.GeneratorFunctionsLayout
import Ecma262.Runtime.IteratorConstructors.Installation
import Ecma262.Runtime.TypedConstructorsAbstract
import Ecma262.Runtime.ViewConstructorsInstallation
import Ecma262.Runtime.TypedConstructorsInstallation
import Ecma262.Runtime.Uint8Audit.Installation
import Ecma262.Runtime.AsyncFunctionAuditLayout
import Ecma262.Runtime.BufferConstructors.Installation
import Ecma262.Runtime.StackConstructors.Installation
import Ecma262.Runtime.PromiseAudit.Verify
import Ecma262.Runtime.WeakConstructors.Installation
import Ecma262.Runtime.FundamentalConstructors.Prototypes
import Ecma262.Runtime.CollectionConstructors.Live
import Ecma262.Runtime.FundamentalConstructors.Realm
import Ecma262.Runtime.StandardConstructors.Family
import Checks.RealmAudit

namespace Checks.Constructors
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.RealmAudit Checks.RealmLayout Checks.RealmAudit
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
set_option maxHeartbeats 80000000

/-- The constructor identities are checked on one execution
of the realm initialization algorithm, including the builtin tags. -/
def all (r : Realm) (h : Heap) :=
  Runtime.ErrorAudit.verify r h &&
    Runtime.RegExpPublic.verify r h &&
    Runtime.BooleanAudit.verify r h &&
    Runtime.ObjectPublic.verify r h &&
    Runtime.FunctionPrototype.verify r h &&
    Runtime.StandardConstructors.test r h &&
    Runtime.FundamentalConstructors.verify r h &&
    Runtime.CollectionConstructors.verify r h &&
    Runtime.FundamentalConstructors.verifyPrototypes r h &&
    Runtime.WeakConstructors.verify r h &&
    Runtime.PromiseAudit.verify r h &&
    Runtime.BufferConstructors.verify r h &&
    Runtime.StackConstructors.verify r h &&
    Runtime.ViewConstructors.verify r h &&
    Runtime.TypedConstructors.verify r h &&
    Runtime.Uint8Audit.verify r h &&
    Runtime.AsyncFunctionAudit.verify r h &&
    Runtime.TypedConstructors.abstractVerify r h &&
    Runtime.TypedCallbacks.unshadowed r h &&
    Runtime.GeneratorFunctions.verify r h &&
    Runtime.IteratorConstructors.verify r h &&
    Runtime.ProxyAudit.verify r h &&
    Runtime.AtomicsAudit.verify r h &&
    Runtime.JSONAudit.verify r h &&
    Runtime.StringAudit.verify r h &&
    Runtime.NumberAudit.verify r h &&
    Runtime.BigIntAudit.verify r h &&
    Runtime.SymbolAudit.verify r h &&
    Runtime.DateAudit.Layout.verify r h &&
    Runtime.Flatten.verify r h &&
    Runtime.ArrayFrom.verify r h &&
    Runtime.ArrayIteration.verify r h &&
    Runtime.ReflectAudit.verify r h

def inspectCode (r : Realm) (s : State) : Option Bool :=
  ((Index.plan r).run (Index.start s)).bind fun (_,a) =>
    ((Index.globalPlan r).run a).map fun (_,b) =>
      all r (Index.state b).heap

theorem inspect_eq (r : Realm) (s : State) :
    inspectCode r s = (checkpoints r s {} .concurrent).map
      (fun (_,b) => all r b.heap) := by
  have core := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at core
  unfold inspectCode checkpoints runRest
  rw [← core]
  cases (Index.plan r).run (Index.start s) with
  | none => rfl
  | some pair =>
    obtain ⟨_,a⟩ := pair
    simp only [Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (Index.globalPlan r).agree]
    cases (Index.globalPlan r).run a <;> rfl

def checkMode (mode : Bool) (p : Policies) : Bool :=
  let r := realm {p with browser := mode}
  decide (inspectCode r (Certificate.first r) = some true)

set_option Elab.async false in
private theorem by_mode (b : Bool) : checkMode b (Certificate.representative (checkMode b)) = true := by
  cases b <;> simp only [checkMode,inspectCode,Index.plan_run,throughWeak,
    throughGenerators,sorted_rows] <;> decide +kernel

theorem verified (b : Bool) (p : Policies) : checkMode b p = true :=
  Certificate.all_policies (by_mode b) p

theorem initialized (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      (∃ ready, StandardObjects.Initialized r {} false false false (stageDispatch r)
        empty a.heap ready b.heap b.heap r.globalObject) ∧
      (∀ k, Runtime.StandardConstructors.Resolved r a.heap b.heap k ∧
        Runtime.StandardConstructors.Installed r b.heap k) ∧
      (∀ k, Runtime.FundamentalConstructors.Installed r b.heap k) ∧
      Runtime.FundamentalConstructors.Prototypes r b.heap ∧
      Runtime.WeakConstructors.Installed r b.heap ∧
      Runtime.PromiseAudit.Record r b.heap ∧
      Runtime.BufferConstructors.Installed r b.heap ∧
      Runtime.StackConstructors.Installed r b.heap ∧
      Runtime.ViewConstructors.Installed r b.heap ∧
      Runtime.TypedConstructors.Installed r b.heap ∧
      Runtime.Uint8Audit.Installed r b.heap ∧
      Runtime.AsyncFunctionAudit.Record r b.heap ∧
      Runtime.TypedConstructors.Abstract r b.heap ∧
      Runtime.TypedCallbacks.unshadowed r b.heap = true ∧
      Runtime.GeneratorFunctions.Record r b.heap ∧
      Runtime.IteratorConstructors.Installed r b.heap ∧
      Runtime.ProxyAudit.Installed r b.heap ∧
      Runtime.AtomicsAudit.Installed r b.heap ∧
      Runtime.JSONAudit.Installed r b.heap ∧
      Runtime.StringAudit.Record r b.heap ∧
      Runtime.NumberAudit.Installed r b.heap ∧
      Runtime.BigIntAudit.Installed r b.heap ∧
      Runtime.SymbolAudit.Installed r b.heap ∧
      Runtime.DateAudit.Installed r b.heap r.browser r.browser r.browser ∧
      Runtime.Flatten.Installed r b.heap ∧
      Runtime.ArrayFrom.Installed r b.heap ∧
      Runtime.ArrayIteration.Installed r b.heap ∧
      Runtime.ReflectAudit.Installed r b.heap ∧
      (∀ k, Runtime.CollectionConstructors.Resolved r a.heap b.heap k ∧
        Runtime.CollectionConstructors.Live k r b.heap) := by
  intro r
  obtain ⟨a,b,found,_,_,_⟩ := Certificate.observations p
  have ok := verified p.browser p
  change decide (inspectCode r (Certificate.first r) = some true) = true at ok
  rw [decide_eq_true_eq,inspect_eq,found,Option.map_some,Option.some.injEq] at ok
  have cert := certificate p
  change Runtime.RealmAudit.inspect r (Certificate.first r) = _ at cert
  unfold Runtime.RealmAudit.inspect at cert
  rw [found,Option.map_some,Option.some.injEq] at cert
  have start := bootstrap r (Certificate.first r) empty
    (execution p 0) (free_after_errors p 0).1 {} .concurrent found
  have post := report_sound (before := empty) (fun _ => rfl) (intrinsic_injective p 0) cert
  have owner := (frame (s := Certificate.first r) (initialOwners p) (universal p) found).2.1
  simp only [all,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,_,standard,fundamental,collections,protos,weak,promise,
    buffers,stacks,viewconstructors,typedconstructors,uint8audit,asyncfunctionaudit,
    typedBase,unshadowed,generators,iterators,proxy,atomics,json,
    strings,numberProof,bigintProof,symbolProof,dateProof,arrayProof,fromProof,iterProof,reflect⟩ := ok
  exact ⟨a,b,start,Runtime.RealmAudit.initialized start found post,
    fun k => ⟨Runtime.StandardConstructors.resolve post k,
      Runtime.StandardConstructors.installed owner standard k⟩,
    Runtime.FundamentalConstructors.sound owner fundamental,
    Runtime.FundamentalConstructors.prototypes_sound owner protos,
    Runtime.WeakConstructors.sound owner weak,
    Runtime.PromiseAudit.sound owner promise,
    Runtime.BufferConstructors.sound owner buffers,
    Runtime.StackConstructors.sound owner stacks,
    Runtime.ViewConstructors.sound owner viewconstructors,
    Runtime.TypedConstructors.sound owner typedconstructors,
    Runtime.Uint8Audit.sound owner uint8audit,
    Runtime.AsyncFunctionAudit.sound owner asyncfunctionaudit,
    Runtime.TypedConstructors.abstractSound owner typedBase,
    unshadowed,
    Runtime.GeneratorFunctions.sound owner generators,
    Runtime.IteratorConstructors.sound owner iterators,
    Runtime.ProxyAudit.sound owner proxy,
    Runtime.AtomicsAudit.sound owner atomics,
    Runtime.JSONAudit.sound owner json,
    Runtime.StringAudit.sound owner strings,
    Runtime.NumberAudit.sound owner numberProof,
    Runtime.BigIntAudit.sound owner bigintProof,
    Runtime.SymbolAudit.sound owner symbolProof,
    Runtime.DateAudit.Layout.sound owner dateProof,
    Runtime.Flatten.sound owner arrayProof,
    Runtime.ArrayFrom.sound owner fromProof,
    Runtime.ArrayIteration.sound owner iterProof,
    Runtime.ReflectAudit.sound owner reflect,
    fun k => ⟨Runtime.CollectionConstructors.resolve post k,
      Runtime.CollectionConstructors.live owner collections k⟩⟩

theorem methods (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Runtime.ObjectPublic.Installed r b.heap ∧ Runtime.FunctionPrototype.Installed r b.heap ∧
      Runtime.WeakConstructors.Installed r b.heap ∧ Runtime.BooleanAudit.Installed r b.heap := by
  intro r
  obtain ⟨a,b,found,_,_,_⟩ := Certificate.observations p
  have ok := verified p.browser p
  change decide (inspectCode r (Certificate.first r) = some true) = true at ok
  rw [decide_eq_true_eq,inspect_eq,found,Option.map_some,Option.some.injEq] at ok
  have start := bootstrap r (Certificate.first r) empty
    (execution p 0) (free_after_errors p 0).1 {} .concurrent found
  have owner := (frame (s := Certificate.first r) (initialOwners p) (universal p) found).2.1
  simp only [all,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,booleans,objects,functions,_,_,_,_,weak,_⟩ := ok
  exact ⟨a,b,start,Runtime.ObjectPublic.sound owner objects,
    Runtime.FunctionPrototype.sound owner functions,
    Runtime.WeakConstructors.sound owner weak,Runtime.BooleanAudit.sound owner booleans⟩

theorem errors_and_regexps (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Runtime.ErrorAudit.Installed r b.heap ∧ Runtime.RegExpPublic.Installed r b.heap := by
  intro r
  obtain ⟨a,b,found,_,_,_⟩ := Certificate.observations p
  have ok := verified p.browser p
  change decide (inspectCode r (Certificate.first r) = some true) = true at ok
  rw [decide_eq_true_eq,inspect_eq,found,Option.map_some,Option.some.injEq] at ok
  have start := bootstrap r (Certificate.first r) empty
    (execution p 0) (free_after_errors p 0).1 {} .concurrent found
  have owner := (frame (s := Certificate.first r) (initialOwners p) (universal p) found).2.1
  simp only [all,Bool.and_eq_true,and_assoc] at ok
  exact ⟨a,b,start,Runtime.ErrorAudit.sound owner ok.1,Runtime.RegExpPublic.sound owner ok.2.1⟩

theorem regExp (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Runtime.RegExpPublic.Installed r b.heap := by
  obtain ⟨a,b,start,_,regexps⟩ := errors_and_regexps p
  exact ⟨a,b,start,regexps⟩

theorem errors (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Runtime.ErrorAudit.Installed r b.heap := by
  obtain ⟨a,b,start,errs,_⟩ := errors_and_regexps p
  exact ⟨a,b,start,errs⟩

end Checks.Constructors
