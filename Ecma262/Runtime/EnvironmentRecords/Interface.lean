module

public import Ecma262.Runtime.EnvironmentRecords.Declarative
public import Ecma262.Runtime.EnvironmentRecords.This

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- The three direct subclasses of the abstract type. A Global record
contains two records, but is not itself a Declarative or Object record. -/
inductive Branch where
  | declarative
  | object
  | global
  deriving DecidableEq

def branch : Environment → Branch
  | .declarative _ | .function _ | .module _ => .declarative
  | .object _ => .object
  | .global _ => .global

def inherited : Environment → Option Declarative
  | .declarative d => some d
  | .function f => some f.toDeclarative
  | .module m => some m.toDeclarative
  | _ => none

theorem hierarchy (e : Environment) :
    (branch e = .declarative ↔ ∃ d, inherited e = some d) ∧
    (branch e = .object ↔ ∃ obj, e = .object obj) ∧
    (branch e = .global ↔ ∃ g, e = .global g) := by
  cases e <;> simp [branch,inherited]

theorem inherited_outer (sub : inherited e = some d) : e.outer = d.outer := by
  cases e <;> simp [inherited] at sub <;> cases sub <;> rfl

def hasSuper (home : ObjectId → Option ObjectId) : Environment → Bool
  | .function f => f.hasSuper home
  | .declarative d => d.hasSuper
  | .module m => m.toDeclarative.hasSuper
  | .object o => o.hasSuper
  | .global g => g.hasSuper

theorem super_iff (e : Environment) (home : ObjectId → Option ObjectId) :
    hasSuper home e = true ↔
      ∃ f o, e = .function f ∧ f.thisBinding ≠ .lexical ∧ home f.functionObject = some o := by
  cases e <;> simp [hasSuper,FunctionEnv.hasSuper,FunctionEnv.hasThis,Declarative.hasSuper,
    ObjectEnv.hasSuper,GlobalEnv.hasSuper,Option.isSome_iff_exists]

theorem this_iff_kind (e : Environment) :
    e.hasThis = true ↔ (∃ g, e = .global g) ∨ (∃ m, e = .module m) ∨
      ∃ f, e = .function f ∧ f.thisBinding ≠ .lexical := by
  cases e <;> simp [Environment.hasThis,FunctionEnv.hasThis]

theorem with_base_iff (e : Environment) :
    e.withBaseObject = .object obj ↔ ∃ outer, e = .object ⟨obj,true,outer⟩ := by
  cases e with
  | object o => cases o with | mk _ flag _ => cases flag <;> simp [Environment.withBaseObject,ObjectEnv.withBaseObject]
  | _ => simp [Environment.withBaseObject]

/-- The eleven methods of the abstract type, indexed by the result
type of their normal completion. -/
inductive Operation : Type → Type where
  | hasBinding (name : JSString) : Operation Bool
  | createMutableBinding (name : JSString) (deletable : Bool) : Operation Unit
  | createImmutableBinding (name : JSString) (strict : Bool) : Operation Unit
  | initializeBinding (name : JSString) (value : Value) : Operation Unit
  | setMutableBinding (name : JSString) (value : Value) (strict : Bool) : Operation Unit
  | getBindingValue (name : JSString) (strict : Bool) : Operation Value
  | deleteBinding (name : JSString) : Operation Bool
  | hasThisBinding : Operation Bool
  | getThisBinding : Operation Value
  | hasSuperBinding : Operation Bool
  | withBaseObject : Operation Value

def superBinding : Environment → Program Bool
  | .function f => do
    unless f.hasThis do return false
    return (← read f.functionObject).homeObject.isSome
  | _ => .done false

/-- Dispatch through the actual heap record, including inherited methods.
Binding methods may change the environment store or invoke user code. -/
def perform (r : Realm) (i : EnvId) : Operation α → Program α
  | .hasBinding n => do hasBinding r (← readEnv i) n
  | .createMutableBinding n d => createBinding i n (.mutableBinding d)
  | .createImmutableBinding n s => createBinding i n (.immutableBinding s)
  | .initializeBinding n v => initializeBinding i n v
  | .setMutableBinding n v s => setMutableBinding i n v s
  | .getBindingValue n s => getBindingValue i n s
  | .deleteBinding n => deleteBinding i n
  | .hasThisBinding => do return (← readEnv i).hasThis
  | .getThisBinding => do getThisBinding (← readEnv i)
  | .hasSuperBinding => do superBinding (← readEnv i)
  | .withBaseObject => do return (← readEnv i).withBaseObject

/-- Function objects are present in the heap when their slots are
consulted. Lexical functions never consult the home object for super. -/
def HomeAvailable (h : Heap) : Environment → Prop
  | .function f => f.hasThis → ∃ c, h.objects f.functionObject = some c
  | _ => True

def homeOf (h : Heap) (o : ObjectId) := (h.objects o).bind Cell.homeObject

variable {h after : Heap} {δ : Dispatch} {e : Environment} {i : EnvId} {r : Realm}

theorem super_binding_iff (found : h.envs i = some e) (available : HomeAvailable h e) :
    Runs δ h (perform r i .hasSuperBinding) after out ↔
      after = h ∧ out = .ok (hasSuper (homeOf h) e) := by
  simp only [perform,bind,read_at found]
  cases e with
  | function f =>
    cases yes : f.hasThis with
    | false =>
      simp only [superBinding,yes,Bool.false_eq_true,ite_false,hasSuper,FunctionEnv.hasSuper,
        Bool.false_and]
      exact finish_iff
    | true =>
      obtain ⟨cell,slot⟩ := available yes
      simp only [superBinding,yes,ite_true,hasSuper,FunctionEnv.hasSuper,Bool.true_and,homeOf,slot,
        Option.bind_some]
      constructor
      · intro run
        cases run with
        | step cmd tail =>
          obtain ⟨_,ok,rfl,rfl⟩ := evidence cmd
          have := Option.some.inj (ok.symm.trans slot)
          cases this
          cases tail
          exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact .step (.read slot) .done
  | _ => exact finish_iff

theorem has_this_iff (found : h.envs i = some e) :
    Runs δ h (perform r i .hasThisBinding) after out ↔ after = h ∧ out = .ok e.hasThis := by
  simp only [perform,bind,read_at found]
  exact finish_iff

theorem base_iff (found : h.envs i = some e) :
    Runs δ h (perform r i .withBaseObject) after out ↔
      after = h ∧ out = .ok e.withBaseObject := by
  simp only [perform,bind,read_at found]
  exact finish_iff

/-- These operations have no concrete evaluation rule on the
indicated records. A failure of an assertion is not a throw completion. -/
inductive Unused : Environment → Operation α → Prop where
  | declarative : Unused (.declarative d) .getThisBinding
  | object : Unused (.object o) .getThisBinding
  | immutable : Unused (.object o) (.createImmutableBinding n s)
  | module : Unused (.module m) (.deleteBinding n)

theorem no_unused (found : h.envs i = some e) (illegal : Unused e op) :
    ¬ Runs δ h (perform r i op) after out := by
  cases illegal with
  | declarative | object =>
    simp only [perform,bind,read_at found]
    exact no_required
  | immutable => exact BindingDomain.object_immutable found
  | module => exact BindingDomain.module_delete found

end Ecma262.Runtime.EnvironmentRecords
