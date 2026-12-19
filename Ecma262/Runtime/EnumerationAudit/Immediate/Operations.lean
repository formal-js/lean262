module

public import Ecma262.Runtime.EnumerationAudit.Immediate.State

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- Factor the two actual loop bodies at their shared decision points.
The equalities below are definitional, including the timing of each
private write relative to the corresponding internal-method call. -/
def parent (r : Realm) (id : ObjectId) (token : σ) (s : ForInIterator) (obj : ObjectId) :
    Program (σ ⊕ Value) := do
  let proto ← invoke obj .getProto
  writeForIn id {s with object := proto,objectVisited := false}
  if proto.isNone then return .inr (.object (← createIterResultObject r .undefined true))
  return .inl token

def take (r : Realm) (id : ObjectId) (token : σ) (s : ForInIterator) (obj : ObjectId)
    (name : JSString) (rest : List JSString) : Program (σ ⊕ Value) := do
  let popped := {s with remaining := rest}
  writeForIn id popped
  unless s.visited.contains name do
    if let some desc ← invoke obj (.own (.str name)) then
      writeForIn id {popped with visited := s.visited ++ [name]}
      if desc.enumerable then
        return .inr (.object (← createIterResultObject r (.string name) false))
  return .inl token

def scan (r : Realm) (id : ObjectId) (token : σ) (s : ForInIterator) (obj : ObjectId) :
    Program (σ ⊕ Value) :=
  match s.remaining with
  | name :: rest => take r id token s obj name rest
  | _ => parent r id token s obj

def snapshot (id : ObjectId) (token : σ) (s : ForInIterator) (obj : ObjectId)
    (p : Policy) : Program (σ ⊕ Value) := do
  let keys ← invoke obj .ownKeys
  writeForIn id (schedule p obj s keys)
  return .inl token

def step (r : Realm) (id : ObjectId) (token : σ) (s : ForInIterator) (obj : ObjectId)
    (mode : Option (Policy × Bool)) : Program (σ ⊕ Value) :=
  match mode with
  | none => do
    if !s.objectVisited then
      let keys ← invoke obj .ownKeys
      writeForIn id {s with objectVisited := true,remaining := s.remaining ++ stringKeysOnly keys}
      return .inl token
    scan r id token s obj
  | some (policy,entering) => do
    if !s.objectVisited || entering then
      let keys ← if !s.objectVisited || policy.refresh (cursor obj s)
        then invoke obj .ownKeys else pure []
      writeForIn id (schedule policy obj s keys)
      return .inl token
    scan r id token s obj

def loop (r : Realm) (id : ObjectId) (token : σ) (mode : Option (Policy × Bool)) :
    Program (σ ⊕ Value) := do
  let s ← required (← read id).forInIterator
  let some obj := s.object | required none
  step r id token s obj mode

theorem reference_eq {id : ObjectId} :
    forInNext r (.object id) = Program.repeatFrom () (fun _ => loop r id () none) := rfl

theorem scheduled_eq {id : ObjectId} :
    scheduledStep r id p entering = loop r id false (some (p,entering)) := rfl

/-- At most one visible processing action accompanies each loop turn.
An immediate-policy reshuffle with no refresh is silent. -/
inductive Move (δ : Dispatch) : Heap → Frontier → Heap → Frontier → Prop
  | same : Move δ h f h f
  | action (step : Process δ h f mid g) : Move δ h f mid g

/-- Restrict the private-state condition to actual current objects
at reachable frontiers, so unreachable exotic objects impose no premise. -/
def PrivateAt (δ : Dispatch) (id : ObjectId) (m : Heap) (current : Option ObjectId) : Prop :=
  ∀ {α : Type} (q : Query α) {h final s obj out}, current = some obj →
    Holds m id s h → Runs δ h (invoke obj q.method) final out →
      ∃ after, Runs δ m (invoke obj q.method) after out ∧ Holds after id s final ∧ q.valid out

inductive Reach (δ : Dispatch) (m : Heap) (f : Frontier) : Heap → Frontier → Prop
  | start : Reach δ m f m f
  | more (previous : Reach δ m f mid g) (step : Process δ mid g final last) :
      Reach δ m f final last

def PrivateFrom (δ : Dispatch) (id : ObjectId) (m : Heap) (f : Frontier) : Prop :=
  ∀ {model g}, Reach δ m f model g → PrivateAt δ id model g.current

theorem PrivateCalls.localize {id : ObjectId} (privateCalls : PrivateCalls δ id) :
    PrivateFrom δ id m f := by
  intro _ _ _ _ query _ _ _ _ _ _ holds run
  exact privateCalls query holds run

theorem PrivateFrom.after {id : ObjectId} (privateCalls : PrivateFrom δ id m f)
    (move : Move δ m f model g) : PrivateFrom δ id model g := by
  intro later last path
  apply privateCalls
  induction path with
  | start =>
    cases move with
    | same => exact .start
    | action step => exact .more .start step
  | more _ step ih => exact .more ih step

/-- The last private cursor survives even on a thrown completion.
For a successful call, result allocation is separate from enumeration. -/
inductive Conclusion (r : Realm) (δ : Dispatch) (id : ObjectId) (m : Heap) (f : Frontier) :
    Heap → Outcome Value → Prop
  | normal (answer : Answer δ m f model g result)
      (cursor : Holds model id s actual) (fit : Tracks g s) (available : actual.objects o = none) :
      Conclusion r δ id m f
        (publish r actual o ((result.map Value.string).getD .undefined) result.isNone) (.ok (.object o))
  | abrupt (answer : Interrupted δ m f model err) (cursor : Holds model id s actual) :
      Conclusion r δ id m f actual (.error err)

inductive Progress (σ : Type) (r : Realm) (δ : Dispatch) (id : ObjectId) (m : Heap) (f : Frontier) :
    Heap → Outcome (σ ⊕ Value) → Prop
  | again (move : Move δ m f model g) (cursor : Holds model id s actual) (fit : Tracks g s) :
      Progress σ r δ id m f actual (.ok (.inl token))
  | stop (answer : Conclusion r δ id m f actual (.ok value)) :
      Progress σ r δ id m f actual (.ok (.inr value))
  | fail (answer : Conclusion r δ id m f actual (.error err)) :
      Progress σ r δ id m f actual (.error err)

theorem Conclusion.prepend {id : ObjectId} (move : Move δ m f model g)
    (last : Conclusion r δ id model g actual out) : Conclusion r δ id m f actual out := by
  cases move with
  | same => exact last
  | action step =>
    cases last with
    | normal ans cursor fit free => exact .normal (.more step ans) cursor fit free
    | abrupt ans cursor => exact .abrupt (.more step ans) cursor

end Ecma262.Runtime.Enumeration.Immediate
