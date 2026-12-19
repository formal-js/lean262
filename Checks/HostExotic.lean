import Ecma262.Runtime.HostLayer.Exotic
import Ecma262.Runtime.ReferenceRecords.Private

namespace Checks.HostExotic
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Invariants
open Ecma262.Runtime.HostLayer.Exotic
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {h final : Heap} {o : ObjectId} {c : Cell}

/-- A nonempty host with both function methods and virtual read access
meets the entire internal-method contract for arbitrary finite traces. -/
def callableCell : Cell :=
  {base := Ordinary.create none,flavor := .hostExotic,callable := true,constructor := true}

def single (o : ObjectId) : Heap :=
  {objects := fun t => if t = o then some callableCell else none,envs := fun _ => none}

theorem read_only (r : Realm) (o : ObjectId) (lookup : ReadOnly.Lookup)
    (key : Key) (recv : Value) (args : List Value) :
    let h := single o
    let δ := ecmaDispatch r {} (ReadOnly.host lookup)
    ObjectBehaviors r {} δ h (fun _ => False) (fun _ => False) (fun _ _ {_} _ => False) ∧
      Runs δ h (invoke o (.get key recv)) h (.ok ((lookup o key).getD .undefined)) ∧
      Runs δ h (call (.object o) recv args) h (.ok recv) ∧
      Runs δ h (construct o args) h (.ok o) := by
  intro h δ
  have live : h.objects o = some callableCell := by simp [h,single]
  have region : ReadOnly.Region h := by
    intro t c found
    simp only [h,single] at found
    split at found <;> try contradiction
    cases found
    exact ⟨rfl,fun _ => rfl⟩
  have route : Routed δ := ecma r {} _ _
  have host : δ.host = ReadOnly.host lookup := rfl
  refine ⟨ReadOnly.behavior route host region r {},
    (ReadOnly.runs route host region live (m := .get key recv) rfl).mpr ⟨rfl,rfl⟩,
    .step (.read live) ?_,?_⟩
  · exact (ReadOnly.runs route host region live (m := .call recv args) rfl).mpr ⟨rfl,rfl⟩
  · exact (ReadOnly.runs route host region live (m := .construct args o) rfl).mpr ⟨rfl,rfl⟩

/-- Deliberately adversarial hook. The two helper replies must be
ignored, and a raw generator return is never a language completion. -/
def hostile : Host where
  methods := fun _ _ _ m => match m with
    | .isArray => some (.done true)
    | .protoCycle _ => some (.done true)
    | _ => some (.fail (.returned .undefined))

theorem protected_methods (r : Realm) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (other : o ≠ target) :
    let δ := ecmaDispatch r {} hostile
    (Runs δ h (isArray (.object o)) final result ↔ final = h ∧ result = .ok false) ∧
    (Runs δ h (invoke o (.protoCycle target)) final result ↔ final = h ∧ result = .ok false) ∧
    (∀ finish out, ¬Runs δ h (invoke o .getProto) finish out) := by
  intro δ
  have route : Routed δ := ecma r {} _ _
  refine ⟨route.not_array live kind,?_,?_⟩
  · simpa only [decide_eq_false other] using
      route.stop (target := target) (final := final) (result := result) live kind rfl
  · intro finish out bad
    obtain ⟨p,code,run⟩ := (route.execution live kind).mp bad
    change some (HostLayer.checked (.fail (.returned .undefined))) = some p at code
    cases code
    obtain ⟨raw,valid⟩ := HostLayer.checked_iff.mp run
    cases raw
    contradiction

theorem missing_table (r : Realm) (kind : c.flavor = .hostExotic)
    (opts : ScriptSyntax.Options) (unsupported : {α : Type} → Method α → Prop) :
    ¬MethodTable r opts (ecmaDispatch r opts) h o c unsupported := by
  intro table
  obtain ⟨_,_,complete,_⟩ := (Routed.table_iff (ecma r opts {} none) kind).mp table
  obtain ⟨_,impossible⟩ := complete .ownKeys rfl rfl
  contradiction

def attempt (o : ObjectId) (c : Cell) : Program Bool := do
  write o {c with base := c.base.preventExtensions}
  .raise .typeError

def rejects : Host where
  methods := fun _ obj cell m => match m with
    | .prevent => some (attempt obj cell)
    | _ => none

/-- A rejection may have side effects before it throws. The attempted
operation in this test cannot finish normally or in the original heap. -/
theorem effect_before_throw (r : Realm) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (valid : c.constructor = true → c.callable = true)
    (openBefore : c.base.extensible = true) :
    let δ := ecmaDispatch r {} rejects
    unsupportedExoticUse δ h o .prevent ∧
      ¬Runs δ h (invoke o .prevent) h (.error (.fault .typeError)) := by
  intro δ
  have route : Routed δ := ecma r {} _ _
  have code : δ.host.methods h.contexts o c .prevent = some (attempt o c) := rfl
  let closed := {c with base := c.base.preventExtensions}
  have effect (finish out) (run : Runs δ h (attempt o c) finish out) :
      finish = h.set o closed ∧ out = .error (.fault .typeError) := by
    unfold attempt at run
    obtain ⟨mid,answer,change,rest⟩ := Conventions.steps_iff.mp run
    change ReferenceRecords.run δ (write o closed) h mid answer at change
    rw [ReferenceRecords.run_write] at change
    obtain ⟨_,rfl,rfl⟩ := change
    cases rest
    exact ⟨rfl,rfl⟩
  constructor
  · apply (route.unsupported_iff live kind valid (m := .prevent) rfl rfl code).mpr
    exact ⟨⟨_,.step (.write live) .done⟩,fun finish out run _ => (effect finish out run).2⟩
  · intro run
    obtain ⟨⟨p,got,raw⟩,_⟩ := (route.delegated live kind valid (m := .prevent) rfl rfl).mp run
    cases code.symm.trans got
    have changed := (effect _ _ raw).1
    have equality : c = closed := by
      have here := congrArg (fun s : Heap => s.objects o) changed
      simp only [live,Heap.set,ite_true] at here
      exact Option.some.inj here
    have closedNow : c.base.extensible = false := congrArg (fun u : Cell => u.base.extensible) equality
    exact Bool.noConfusion (openBefore.symm.trans closedNow)

/-- If a host has selected the ordinary GetPrototypeOf algorithm,
cycle detection follows [[Prototype]], even if hostile callbacks
would have returned something else. -/
theorem prototype_edge (r : Realm) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (next : c.base.prototype = some parent)
    (other : o ≠ target) :
    let δ := ecmaDispatch r {} {hostile with ordinaryGetPrototypeOf := fun _ => true}
    Runs δ h (invoke o .getProto) h (.ok (some parent)) ∧
      (Runs δ h (invoke o (.protoCycle target)) final result ↔
        Runs δ h (invoke parent (.protoCycle target)) final result) := by
  intro δ
  have route : Routed δ := ecma r {} _ _
  obtain ⟨read,follow⟩ := route.follow (target := target) (final := final) (result := result)
    live kind rfl
  rw [next] at read
  simp only [protoCycle,other,ite_false,kind,next] at follow
  exact ⟨read,follow⟩

theorem absent_function_methods (r : Realm) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (nc : c.callable = false) (nt : c.constructor = false)
    (recv : Value) (args : List Value) :
    let δ := ecmaDispatch r {} (ReadOnly.host (fun _ _ => none))
    δ.body h.contexts o c (.call recv args) = none ∧
    δ.body h.contexts o c (.construct args o) = none ∧
    Runs δ h (call (.object o) recv args) h (.error (.fault .typeError)) ∧
    ∀ f out, ¬ Runs δ h (construct o args) f out := by
  intro δ
  have route : Routed δ := ecma r {} _ _
  refine ⟨?_,?_,(no_call live nc).mpr ⟨rfl,rfl⟩,fun _ _ => route.no_construct live kind nt⟩
  all_goals rw [route _ _ _ _ kind]; simp [Host.exoticBody,nc,nt]

/-- The hook can select an algorithm but cannot lawfully return
duplicate keys even for a target that is still extensible. -/
theorem duplicate_keys (r : Realm) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (k : Key)
    (host : Host) (bad : host.methods h.contexts o c .ownKeys = some (.done [k,k])) :
    ¬ObjectBehaviors r {} (ecmaDispatch r {} host) h more revocable unsupported := by
  intro rules
  have dup := (keys (ecma r {} host none) rules .nil live kind bad .done).1
  simp at dup

end Checks.HostExotic
