import Ecma262.Runtime.WeakModel.Futures
import Checks.WeakContinuity

namespace Checks.WeakFutures
open Ecma262 Runtime WeakProcessing WeakModel WeakContinuity.Extended
open Checks.WeakContinuity (free builtin method ref weak bare)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def gate := Value.symbol ⟨1⟩
def alias := Value.symbol ⟨2⟩
def visible := Value.object ⟨0⟩

def name (i : Nat) (v : Value) : Value :=
  if i = 1 then
    if v = alias then gate else if v = gate then alias else v
  else v

theorem twice (i : Nat) (v : Value) : name i (name i v) = v := by
  by_cases zero : i = 1
  · have diff : alias ≠ gate := by decide
    by_cases a : v = alias
    · simp [name,a,zero,diff.symm]
    by_cases g : v = gate <;> simp [name,zero,g,a,diff.symm]
  · simp [name,zero]

def names : Names where
  name := name
  localName i v := some (name i v)
  kind := by
    intro i v
    unfold name
    split
    · split
      · subst v; rfl
      · split
        · subst v; rfl
        · rfl
    · rfl
  inverse := by
    intro i v x
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact twice _ _
    · rintro rfl; exact twice _ _

def base (r : Realm) : Heap :=
  ((((free.addSymbol ⟨1⟩ none).set ⟨0⟩ bare).set ref (weak gate)).set method (builtin r))

def read : Program Value := call (.object method) (.object ref) []
def returns (r : Realm) := WeakConstructors.keep (base r) gate

theorem recorded (r : Realm) :
    let δ := obliviousDispatch (ecmaDispatch r) []
    Recording.Runs @emit δ (base r) read (returns r) (.ok gate) [.read gate (.ok gate)] := by
  intro δ
  have live : (base r).objects method = some (builtin r) := rfl
  have body : δ.body (base r).contexts method (builtin r) (.call (.object ref) []) =
      some (withContext {realm := r,function := some method}
        (exposeThrow r (weakRefPrototypeDeref (.object ref)))) := rfl
  refine .step (xs := []) (.leaf rfl (.read live)) ?_
  refine .step (xs := [Event.read gate (.ok gate)]) (ys := []) (h' := returns r)
    (response := .ok gate) (.invoke live body ?_) .done
  refine .step (xs := []) (.leaf rfl .contexts) ?_
  refine .step (xs := []) (.leaf rfl .replaceContexts) ?_
  refine .step (xs := []) (.leaf rfl (.read (c := weak gate) rfl)) ?_
  refine .step (xs := [Event.read gate (.ok gate)]) (ys := []) (.leaf rfl .derefTarget) ?_
  exact .step (xs := []) (.leaf rfl .replaceContexts) .done

def world (r : Realm) : World
  | 0 => base r
  | 1 => WeakConstructors.keep (free.addSymbol ⟨2⟩ none) alias
  | _ => free

def later (r : Realm) : World
  | 0 => returns r
  | i => world r i

inductive Phase | start | compare | finished

def use : Action := .strict visible .null
def access : Action := .other read (fun _ => False)

def branch : Outcome Value → Phase
  | .ok .undefined | .error _ => .finished
  | .ok _ => .compare

def done : Outcome Value → Phase := fun _ => .finished

def program (r : Realm) : Continuation Phase where
  names := names
  dispatch _ := ecmaDispatch r
  current := .start
  next stage agent act k := agent = 0 ∧ match stage with
    | .start => act = access ∧ k = branch
    | .compare => act = use ∧ k = done
    | .finished => False
  environment _ _ _ _ := False
  observable t i _ := t.control i = .compare ∧ t.control (i+1) = .finished
  admits t := ∃ i, t.control i = .finished

def path (r : Realm) : FutureTrace Phase where
  control | 0 => .start | 1 => .compare | _ => .finished
  heaps | 0 => world r | _ => later r
  action | 0 => some ⟨0,access,branch,.ok gate⟩
         | 1 => some ⟨0,use,done,.ok (.boolean false)⟩
         | _ => none

def logs : Nat → List Event | 0 => [.read gate (.ok gate)] | _ => []

theorem log_at (r : Realm) (i : Nat) (op : Transition Phase)
    (hit : (path r).action i = some op) : LogAt (program r) (path r) [] i op (logs i) := by
  match i with
  | 0 => cases hit; exact recorded r
  | 1 => cases hit; exact .done
  | _+2 => cases hit

theorem valid (r : Realm) : Hypothetical (program r) (world r) [] (path r) := by
  refine ⟨rfl,rfl,?_,⟨2,rfl⟩⟩
  intro i
  match i with
  | 0 =>
    refine ⟨⟨rfl,rfl,rfl⟩,rfl,?_,(recorded r).erase⟩
    intro b diff
    cases b
    · exact False.elim (diff rfl)
    · rfl
  | 1 => exact ⟨⟨rfl,rfl,rfl⟩,rfl,(fun _ _ => rfl),.done⟩
  | _+2 => exact .inl ⟨rfl,rfl⟩

/-- The kept symbol is known to the two agents by different local
names. The other identity is absent from both kept lists. The program
observes it only on the nonempty branch of a genuine built-in call. -/
theorem protected_object (r : Realm) :
    (∀ a v, v ∈ (world r a).keptAlive → names.name a v ≠ visible) ∧
    ∀ sweep : Sweep (program r) (world r), visible ∉ sweep.targets := by
  constructor
  · intro a v mem
    match a with
    | 0 => cases mem
    | 1 =>
      obtain rfl := List.mem_singleton.mp (show v ∈ [alias] from mem)
      exact (by decide : names.name 1 alias ≠ visible)
    | _+2 => cases mem
  have support : Supported (program r) (world r) visible := by
    refine .seen (valid r) ⟨1,⟨0,use,done,.ok (.boolean false)⟩,visible,rfl,
      Or.inl rfl,⟨rfl,rfl⟩,rfl⟩ logs (log_at r) ?_
    intro i op hit x ans mem
    cases i with
    | zero =>
      cases hit
      cases List.mem_singleton.mp mem
      exact Supported.kept 1 alias (.head _)
    | succ => cases mem
  exact support.excluded

end Checks.WeakFutures
