module

public import Ecma262.Runtime.EnvironmentRecords.Construction
public import Ecma262.Runtime.EnvironmentRecords.Import
public import Ecma262.Runtime.EnvironmentRecords.Object
public import Ecma262.Runtime.EnvironmentRecords.Private

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- The portion of HasBinding answerable without an object operation.
A global lexical declaration takes precedence over the object record.
Here none means the object method must actually be invoked. -/
def lexicalTest (name : JSString) : Environment → Option Bool
  | .declarative d => some (d.hasBinding name)
  | .function f => some (f.hasBinding name)
  | .module m => some (m.hasBinding name)
  | .global g => if g.declarative.hasBinding name then some true else none
  | .object _ => none

/-- Search the finite outer chain until an effect would be required.
Some none denotes the unresolvable reference at the null terminator. -/
def firstBinding (name : JSString) : List (EnvId × Environment) → Option (Option EnvId)
  | [] => some none
  | (i,e)::rest => do
    if ← lexicalTest name e then return some i
    firstBinding name rest

def reference (name : JSString) (strict : Bool) : Option EnvId → Reference
  | some i => ⟨.binding i name,strict⟩
  | none => ⟨.unresolved name,strict⟩

variable {δ : Dispatch} {h after : Heap} {r : Realm} {strict : Bool}
    {name : JSString} {i : EnvId} {e : Environment} {out : Outcome Reference}

theorem lexical_pure (r : Realm) (test : lexicalTest name e = some b) :
    hasBinding r e name = .done b := by
  cases e with
  | global g =>
    rw [lexicalTest] at test
    split at test
    · rename_i yes
      cases test
      simp only [hasBinding,hasLexicalDeclaration,yes,ite_true]
      rfl
    · contradiction
  | object => contradiction
  | _ => cases test; rfl

theorem lookup_cut (live : h.envs i = some e) (test : lexicalTest name e = some b) :
    Lookup δ r name strict h (some i) after out ↔
      if b then after = h ∧ out = .ok ⟨.binding i name,strict⟩
      else Lookup δ r name strict h e.outer after out := by
  have pureTest := lexical_pure r test
  constructor
  · intro result
    cases result with
    | found entry run =>
      cases Option.some.inj (entry.symm.trans live)
      rw [pureTest] at run
      cases run
      exact ⟨rfl,rfl⟩
    | outer entry run next =>
      cases Option.some.inj (entry.symm.trans live)
      rw [pureTest] at run
      cases run
      exact next
    | abrupt entry run =>
      cases Option.some.inj (entry.symm.trans live)
      rw [pureTest] at run
      cases run
  · intro result
    cases b with
    | true =>
      obtain ⟨rfl,rfl⟩ := result
      exact .found live (by rw [pureTest]; exact .done)
    | false => exact .outer live (by rw [pureTest]; exact .done) result

/-- In a purely lexical search the first matching record shadows
everything below it, even when that binding is uninitialized. The
result is unique and no store, object, or context has changed. -/
theorem first_binding_iff (chain : Chain h start xs)
    (search : firstBinding name xs = some answer) :
    Runs δ h (getIdentifierReference r start name strict) after out ↔
      after = h ∧ out = .ok (reference name strict answer) := by
  rw [identifier_iff]
  induction chain with
  | root =>
    cases search
    constructor
    · intro p; cases p; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .exhausted
  | @scope i e rest live _ ih =>
    rw [firstBinding] at search
    cases test : lexicalTest name e with
    | none => rw [test] at search; contradiction
    | some b =>
      rw [lookup_cut live test]
      rw [test] at search
      cases b
      · exact ih search
      · cases search; rfl

end Ecma262.Runtime.EnvironmentRecords
