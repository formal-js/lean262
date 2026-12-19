import Ecma262.Runtime.WeakContinuity.Extended
import Checks.WeakContinuity

namespace Checks.WeakExtended
open Ecma262 Runtime WeakModel WeakProcessing
open Runtime.WeakContinuity Runtime.WeakContinuity.Extended
open Checks.WeakContinuity (start target weak ref method entry live)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def context (r : Realm) : ExecutionContext := {realm := r}

def body : Bool → Program (Bool ⊕ Unit)
  | true => do
    let _ ← weakRefPrototypeDeref (.object ref)
    return .inl false
  | false => do
    let _ ← invoke ref .prevent
    return .inr ()

def resume : Outcome Value → Program Completion
  | .ok v => .done (.returnValue v)
  | .error e => .fail e

def task : Program Completion := do
  let _ ← Program.repeatFrom true body
  Program.step (.suspendAt 0) resume

def asyncCall (r : Realm) (cap : PromiseCapability) : Program Unit :=
  .startAsync (context r) cap task .endWith

def entered (r : Realm) : Heap := {start r with contexts := [context r]}
def closed := {weak target with base := (weak target).base.preventExtensions}

def suspended (δ : Dispatch) (r : Realm) (cap : PromiseCapability) :=
  {(δ.derefHeap (start r) target).set ref closed with
    suspensions := fun i => if i = 0 then some ⟨context r,cap,resume⟩ else none}

def events (δ : Dispatch) : List Event :=
  [.read target (.ok (δ.derefResult target)),.replace ref (some (weak target)) closed]

variable (r : Realm) (cap : PromiseCapability)

theorem approved (δ : Dispatch) : Authorized (events δ) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl|rest
  · trivial
  cases List.mem_singleton.mp rest
  exact Edit.properties _ _

theorem one (δ : Dispatch) :
    Recording.Runs @emit δ (entered r) (body true)
      (δ.derefHeap (entered r) target) (.ok (.inl false))
      [.read target (.ok (δ.derefResult target))] := by
  have found : (entered r).objects ref = some (weak target) := rfl
  refine .step (xs := []) (.leaf rfl (.read found)) ?_
  exact .step (xs := [Event.read target (.ok (δ.derefResult target))]) (ys := [])
    (.leaf rfl .derefTarget) .done

theorem two (xs : Targets) :
    let δ := obliviousDispatch (ecmaDispatch r) xs
    let mid := δ.derefHeap (entered r) target
    Recording.Runs @emit δ mid (body false) (mid.set ref closed)
      (.ok (.inr ())) [.replace ref (some (weak target)) closed] := by
  intro δ mid
  have found : mid.objects ref = some (weak target) := rfl
  have selected : δ.body mid.contexts ref (weak target) .prevent =
      some (saveChange ref (weak target) (true,(weak target).base.preventExtensions)) := rfl
  refine .step (response := .ok true) (h' := mid.set ref closed) (xs := [Event.replace ref (some (weak target)) closed]) (ys := [])
    (.invoke found selected ?_) .done
  exact .step (xs := [Event.replace ref (some (weak target)) closed]) (ys := [])
    (.leaf rfl (.write found)) .done

/-- Two loop iterations inside one async start. The first read goes
through the abstract operation directly and the second iteration runs
the dispatched ordinary [[PreventExtensions]] before suspension. -/
theorem wait (xs : Targets) :
    let δ := obliviousDispatch (ecmaDispatch r) xs
    Recording.Runs @emit δ (start r) (asyncCall r cap)
      (suspended δ r cap) (.ok ()) (events δ) := by
  intro δ
  have runs := Recording.Repeats.more (body := body) (s := true) (one r δ)
    (.stop (two r xs))
  have susp : Recording.Suspends @emit δ (entered r) task
      ((δ.derefHeap (entered r) target).set ref closed) (.awaitAt 0) resume (events δ) :=
    .afterLoop (ys := []) runs .here
  exact .startAsync (xs := events δ) (ys := []) (.wait susp rfl rfl) .done

theorem uninterrupted (xs : Targets) :
    let δ := obliviousDispatch (ecmaDispatch r) xs
    let f := suspended δ r cap
    Work δ (start r) (asyncCall r cap) f (.ok ()) ∧
      Slot f ref (some target) ∧ Runtime.WeakContinuity.Method r f method ∧
      f.keptAlive = if target ∈ xs then [] else [target] := by
  intro δ f
  obtain ⟨work,framed,retained⟩ := work_of_log (wait r cap xs) (approved _)
  refine ⟨work,framed.slot (live r),framed.method (entry r),?_⟩
  rw [retained]
  have before : (start r).keptAlive = [] := rfl
  by_cases member : target ∈ xs <;>
    simp [events,addition,obliviousDispatch,member,before,List.filterMap_cons]

/-- A low-level host program can issue a write that erases a slot.
The new judgment identifies its exact position and rules out that
unexplained replacement as an ordinary effect. -/
def damage := {weak target with weakRefTarget := some none}
def badHost : Host := {
  debugAction := do
    write ref damage
    return .normal none }

theorem destructive :
    let δ := ecmaDispatch r {} badHost
    let f := (start r).set ref damage
    Runs δ (start r) (.issue .debugAction) f (.ok (.normal none)) ∧
    (∃ events old new, Recording.Runs @emit δ (start r) (.issue .debugAction)
        f (.ok (.normal none)) events ∧
        Event.replace ref (some old) new ∈ events ∧ old.weakRefTarget = some (some target) ∧
        new.weakRefTarget ≠ some (some target) ∧ ¬Edit old new) ∧
    ¬Work δ (start r) (.issue .debugAction) f (.ok (.normal none)) := by
  intro δ f
  have found : (start r).objects ref = some (weak target) := rfl
  have ran : Runs δ (start r) (.issue .debugAction) f (.ok (.normal none)) :=
    .step (.debugAction (.step (.write found) .done)) .done
  have gone : ¬Slot f ref (some target) := by
    rintro ⟨c,seen,payload⟩
    have eq := (Heap.get_set (start r) ref damage).symm.trans seen
    cases eq
    contradiction
  exact ⟨ran,invalidated ran (live r) gone,fun work => gone (work.frame.slot (live r))⟩


section Interval
open Checks.WeakContinuity (after locked goodHooks batch finish)

/-- A completely recorded synchronous interval, with one ordinary
runtime dispatch followed by a registered atomic collection. -/
theorem within : During (goodHooks r) 0 0 2 := by
  intro z _ bound _ noBatch
  rcases z with _|_|z
  · have found : (after r).objects ref = some (weak target) := rfl
    have selected : (ecmaDispatch r).body (after r).contexts ref (weak target) .prevent =
        some (saveChange ref (weak target) (true,(weak target).base.preventExtensions)) := rfl
    have step : Recording.Runs @emit (ecmaDispatch r) (after r) (invoke ref .prevent)
        (locked r) (.ok true) [.replace ref (some (weak target)) closed] := by
      refine .step (xs := [Event.replace ref (some (weak target)) closed]) (ys := [])
        (.invoke found selected ?_) .done
      exact .step (xs := [Event.replace ref (some (weak target)) closed]) (ys := [])
        (.leaf rfl (.write found)) .done
    refine ⟨_,_,_,_,step,?_⟩
    intro e mem
    cases List.mem_singleton.mp mem
    exact Edit.properties _ _
  · exact False.elim (noBatch ⟨_,_,batch r,rfl,rfl,rfl,_,rfl,HEq.rfl⟩)
  · omega

end Interval
end Checks.WeakExtended
