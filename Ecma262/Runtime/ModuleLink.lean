module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime

namespace ModuleLink

/-- The caller of a recursive visit must inspect the *new* status of its
dependency before proceeding to the next request. -/
inductive Frame where
  | enter (m : ModuleId)
  | visit (m : ModuleId) (moduleIndex : Nat) (requests : List Grammar.ModuleRequest)
  | afterVisit (m dep : ModuleId)

structure State where
  frames : List Frame
  stack : List ModuleId -- top first, distinct from the call stack
  index : Nat

abbrev Reply := List ModuleId × Outcome Nat

def settled : ModuleStatus → Bool
  | .linked | .evaluatingAsync | .evaluated => true
  | _ => false

/-- Pop exactly the component through its root, retaining the earlier
unfinished components. The list is the stack as it stands *after* the
recursive visits. -/
def closeComponent (root : ModuleId) : List ModuleId → Program (List ModuleId)
  | [] => required none
  | m :: rest => do
    let x ← readModule m
    if !x.cyclic then return ← required none
    writeModule m { x with status := .linked }
    if m = root then return rest
    closeComponent root rest

def updateAncestor (m dep : ModuleId) (stack : List ModuleId) : Program Unit := do
  let child ← readModule dep
  if !child.cyclic then return
  if child.status = .linking then
    if dep ∉ stack then return ← required none
    let parent ← readModule m
    let a ← required parent.dfsAncestorIndex
    let b ← required child.dfsAncestorIndex
    writeModule m { parent with dfsAncestorIndex := some (min a b) }
  else if !settled child.status || stack.contains dep then
    return ← required none

/-- Both callbacks can throw. On either throw, abandon all remaining
frames but retain the unfinished modules for Link to unwind. -/
def step (initializeEnvironment syntheticLink : ModuleId → Program Unit)
    (s : State) : Program (State ⊕ Reply) := do
  match s.frames with
  | [] => return .inr (s.stack.reverse, .ok s.index)
  | .enter m :: tail =>
    let x ← readModule m
    if !x.cyclic then
      match ← (syntheticLink m).capture with
      | .error e => return .inr (s.stack.reverse, .error e)
      | .ok _ => return .inl {s with frames := tail}
    if x.status == .linking || settled x.status then return .inl {s with frames := tail}
    if x.status ≠ .unlinked then return ← required none
    writeModule m {x with status := .linking, dfsAncestorIndex := some s.index}
    return .inl ⟨.visit m s.index x.requests :: tail, m :: s.stack, s.index + 1⟩
  | .visit m i (req :: rest) :: tail =>
    let x ← readModule m
    let dep ← required (getImportedModule x.loaded req)
    return .inl {s with frames := .enter dep :: .afterVisit m dep :: .visit m i rest :: tail}
  | .afterVisit m dep :: tail =>
    updateAncestor m dep s.stack
    return .inl {s with frames := tail}
  | .visit m i [] :: tail =>
    match ← (initializeEnvironment m).capture with
    | .error e => return .inr (s.stack.reverse, .error e)
    | .ok _ =>
      let x ← readModule m
      let a ← required x.dfsAncestorIndex
      if s.stack.count m ≠ 1 ∨ a > i then return ← required none
      let stack ← if a = i then closeComponent m s.stack else pure s.stack
      return .inl ⟨tail,stack,s.index⟩

/-- Rollback only changes [[Status]]. In particular it does not clear any
environment or reset the ancestor index. -/
def rollback : List ModuleId → Program Unit
  | [] => pure ()
  | m :: rest => do
    let x ← readModule m
    if x.status ≠ .linking then return ← required none
    writeModule m {x with status := .unlinked}
    rollback rest

end ModuleLink

open ModuleLink

/-- The mutable List argument of InnerModuleLinking is returned alongside
the completion in append order, including on the abrupt path. -/
def innerModuleLinking (initializeEnvironment syntheticLink : ModuleId → Program Unit)
    (m : ModuleId) (stack : List ModuleId) (index : Nat) : Program (List ModuleId × Outcome Nat) :=
  Program.repeatFrom ⟨[.enter m],stack.reverse,index⟩ (ModuleLink.step initializeEnvironment syntheticLink)

def moduleLink (initializeEnvironment syntheticLink : ModuleId → Program Unit)
    (m : ModuleId) : Program Unit := do
  let x ← readModule m
  if !x.cyclic || !(x.status == .unlinked || settled x.status) then return ← required none
  let (stack, result) ← innerModuleLinking initializeEnvironment syntheticLink m [] 0
  match result with
  | .error e =>
    rollback stack
    if (← readModule m).status ≠ .unlinked then return ← required none
    .fail e
  | .ok _ =>
    if !settled (← readModule m).status || !stack.isEmpty then return ← required none
    return

end Ecma262.Runtime
