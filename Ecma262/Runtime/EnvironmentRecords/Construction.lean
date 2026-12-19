module

public import Ecma262.Runtime.EnvironmentRecords.Interface

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- The complete outer chain for an occurrence of an environment.
Different occurrences may share any suffix of this list. There is no
bound on the number of enclosing scopes. -/
inductive Chain (h : Heap) : Option EnvId → List (EnvId × Environment) → Prop
  | root : Chain h none []
  | scope (entry : h.envs i = some e) (outer : Chain h e.outer rest) :
      Chain h (some i) ((i,e)::rest)

variable {h after : Heap} {i : EnvId} {e : Environment} {δ : Dispatch}

theorem Chain.unique (one : Chain h start xs) (two : Chain h start ys) : xs = ys := by
  induction one generalizing ys with
  | root => cases two; rfl
  | scope _ _ ih => cases two; grind

theorem Chain.live (path : Chain h start xs) (member : (i,e) ∈ xs) : h.envs i = some e := by
  induction path with
  | root => contradiction
  | scope found _ ih =>
    rcases List.mem_cons.mp member with eq|later
    · cases eq; exact found
    · exact ih later

theorem Chain.preserved (path : Chain h start xs) (fresh : h.envs i = none) :
    Chain (store h i e) start xs := by
  induction path with
  | root => exact .root
  | scope entry _ ih =>
    refine .scope ?_ ih
    rw [elsewhere (by intro eq; subst_vars; grind)]
    exact entry

/-- All five constructors, keeping the abstract operation's object,
environment and target identities. The function's environment and this
mode are obtained from its internal slots. -/
inductive Creation where
  | declarative (outer : Option EnvId)
  | object (obj : ObjectId) (isWith : Bool) (outer : Option EnvId)
  | function (fn : ObjectId) (slots : FunctionSlots) (newTarget : Option ObjectId)
  | global (obj thisValue : ObjectId)
  | module (global : EnvId)

namespace Creation

def record : Creation → Environment
  | .declarative outer => .declarative (.create outer)
  | .object obj isWith outer => .object ⟨obj,isWith,outer⟩
  | .function fn slots target =>
    .function (.create fn (slots.thisMode == .lexical) slots.scope target)
  | .global obj thisValue => .global (.create obj thisValue)
  | .module g => .module (.create g)

def outer : Creation → Option EnvId
  | .declarative parent | .object _ _ parent => parent
  | .function _ slots _ => some slots.scope
  | .global .. => none
  | .module g => some g

/-- Input type obligations additional to the typed arguments and the
existence of the outer environment chain. -/
def inputs (h : Heap) : Creation → Prop
  | .function fn slots _ => ∃ cell, h.objects fn = some cell ∧ cell.flavor = .function slots
  | .module outer => ∃ g, h.envs outer = some (.global g)
  | _ => True

theorem outer_record (c : Creation) : c.record.outer = c.outer := by cases c <;> rfl

theorem initially_empty (c : Creation) (sub : inherited c.record = some d) :
    d.resources = [] ∧ ∀ name, d.bindings name = none := by
  cases c <;> simp [record,inherited] at sub <;> cases sub <;> exact ⟨rfl,fun _ => rfl⟩

theorem module_global (valid : inputs h (.module i)) :
    ∃ g, h.envs i = some (.global g) ∧
      Chain h (record (.module i)).outer [(i,.global g)] ∧
      ∀ n, (ModuleEnv.create i).hasBinding n = false := by
  obtain ⟨g,found⟩ := valid
  exact ⟨g,found,.scope found .root,fun _ => rfl⟩

theorem global_components (obj thisValue : ObjectId) :
    let g := GlobalEnv.create obj thisValue
    g.object = ⟨obj,false,none⟩ ∧ g.declarative = Declarative.create none ∧
      g.getThis = .object thisValue ∧ (Environment.global g).outer = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem function_record (slots : FunctionSlots) (fn : ObjectId) (nt : Option ObjectId) :
    ∃ f, record (.function fn slots nt) = .function f ∧ f.functionObject = fn ∧
      f.outer = some slots.scope ∧ f.newTarget = nt ∧
      f.thisBinding = if slots.thisMode = .lexical then .lexical else .uninitialized := by
  refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
  simp [FunctionEnv.create]

end Creation

/-- Allocation of a record at any permitted fresh identity preserves
the enclosing chain, even if other scopes refer to the same records. -/
theorem allocation_iff (c : Creation) (path : Chain h c.outer xs) :
    Runs δ h (newEnv c.record) after (.ok i) ↔ h.envs i = none ∧
      after = store h i c.record ∧ Chain after (some i) ((i,c.record)::xs) := by
  rw [fresh_iff]
  constructor
  · rintro ⟨_,free,rfl,eq⟩
    cases eq
    refine ⟨free,rfl,.scope at_store ?_⟩
    rw [c.outer_record]
    exact path.preserved free
  · rintro ⟨free,rfl,_⟩
    exact ⟨_,free,rfl,rfl⟩

theorem global_allocation_iff (g : GlobalEnv) :
    Runs δ h (Program.issue (.newGlobalEnv i g)) after out ↔
      h.envs i = none ∧ after = store h i (.global g) ∧ out = .ok () := by
  refine ⟨fun run => issued run,?_⟩
  rintro ⟨free,rfl,rfl⟩
  exact .step (.newGlobalEnv free) .done

end Ecma262.Runtime.EnvironmentRecords
