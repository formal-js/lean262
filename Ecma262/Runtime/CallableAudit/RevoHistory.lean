module

public import Ecma262.Runtime.CallableAudit.RevoDispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Revocation
open Invariants InvariantAudit InvariantAudit.Inherited Nested Traps
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy
variable {rev : ObjectId} {rc pc : Cell} {owner : Realm} {args : List Value}
    {recv : Value} {q : Attempt α} {ans : Outcome α}

variable {tail first : List Invocation} {last : Heap} {revocable : ObjectId → Prop}

def Denied (h : Heap) (trace : List Invocation) (last : Heap) (p rev : ObjectId) : Prop :=
  Dead last p rev ∧ Callable.Extends h last ∧ last.contexts = h.contexts ∧
  ∀ step ∈ trace, ∃ (α : Type) (m : Method α) (err : ObjectId),
    step.event = thrown p m (.object err) ∧ step.before.objects err = none

theorem suffix (run : Trace r D (fun _ => False) h tail last)
    (only : ∀ item ∈ tail, ProxyAudit.addressed p item.event) (dead : Dead h p rev) :
    Denied h tail last p rev := by
  induction run with
  | nil => exact ⟨dead,.refl _,rfl,by simp⟩
  | @cons step steps finish first _ ih =>
    obtain ⟨before,after,⟨id,op,out⟩⟩ := step
    have eq : id = p := only _ (.head _)
    subst id
    obtain ⟨⟨ess,_,action⟩,_⟩ := first.resolve_right (fun no => no)
    change Dead before p rev at dead
    change Runs D before (exposeThrow (current before r) (invoke p op)) after out at action
    obtain ⟨err,fresh,rfl,rfl⟩ := (dead.observe op ess).mp action
    have keep := Callable.Extends.alloc fresh (errorCell ((current before r).errorProto (.native .typeError)))
    obtain ⟨again,move,stack,denied⟩ := ih (fun _ mem => only _ (.tail _ mem)) (dead.later keep)
    refine ⟨again,keep.trans move,stack,?_⟩
    intro item mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,op,err,rfl,fresh⟩
    exact denied _ later

theorem Denied.recommendations (denied : Denied h tail last p rev) (seen : Ledger) :
    recommendationsFrom seen (tail.map Invocation.event) = true := by
  induction tail generalizing seen with
  | nil => rfl
  | cons head more ih =>
    obtain ⟨_,_,_,eq,_⟩ := denied.2.2.2 _ (.head _)
    simp only [List.map_cons,recommendationsFrom,eq,thrown,suggested,advance,Bool.true_and]
    exact ih ⟨denied.1,denied.2.1,denied.2.2.1,fun _ mem => denied.2.2.2 _ (.tail _ mem)⟩ seen

structure Verified (δ : Dispatch) (seen : Ledger) (trace : List Invocation) : Prop where
  check : respects δ seen trace
  absent : persistentAbsence δ seen trace
  recommendations : recommendationsFrom seen (trace.map Invocation.event) = true
  forward : ∀ item ∈ trace, ordinaryTransition item.before item.after

def Switch (h f : Heap) (p : ObjectId) (q : Attempt α) (ans : Outcome α) : Invocation :=
  ⟨h,f,.answer p q.method ans⟩

theorem finish_history (route : Route D r h p t u rev fn q) (link : Link opts h p t u c)
    (known : Remember seen p c)
    (exec : realized r D (Switch h f p q ans))
    (run : Trace r D (fun _ => False) f tail last)
    (only : ∀ item ∈ tail, ProxyAudit.addressed p item.event)
    (permitted : revocable p) :
    let rest := Switch h f p q ans :: tail
    Verified D seen rest ∧ Effect h f p t u rev ∧ Denied f tail last p rev ∧
      ∀ item ∈ rest, exoticTransition revocable item.before item.after ∧
        ∀ i k, missingOK i k item.event := by
  intro rest
  obtain ⟨eff,z,_,keeps,ok⟩ := delivered route link.found link.kind exec
  obtain ⟨ordinary,exotic⟩ := eff.transitions permitted
  have denied := suffix run only eff.dead
  obtain ⟨obj,live,tag,bare,ctor⟩ := eff.dead.proxy
  obtain ⟨_,checked,absent,safe⟩ :=
    ProxyAudit.revoked_history run only live tag bare ctor seen revocable
  have later : ∀ item ∈ rest, exoticTransition revocable item.before item.after ∧
      ∀ i k, missingOK i k item.event := by
    intro item mem
    rcases List.mem_cons.mp mem with rfl|next
    · refine ⟨exotic,?_⟩
      intro i k
      cases q <;> cases ans <;> trivial
    exact ⟨(safe _ next).2.2,(safe _ next).1⟩
  refine ⟨⟨?_,?_,?_,?_⟩,eff,denied,later⟩
  · have accept := ok.accepts (known.atTarget.move keeps)
    obtain ⟨_,⟨_,found,has⟩,_⟩ := exec.1
    refine ⟨?_,?_,?_⟩
    · change ((seen p).accepts q.method ans &&
        checkFrom (advance seen (.answer p q.method ans)) (tail.map Invocation.event)) = true
      rw [accept,Ecma262.Runtime.CallableAudit.Traps.skip,checked.1];rfl
    · refine ⟨⟨_,found,has,link.calls _ found⟩,?_⟩
      cases ans with
      | ok => cases q <;> exact ⟨True.intro,fun _ => True.intro⟩
      | error err => cases err <;> first | contradiction | trivial
    change obligations D (advance seen (.answer p q.method ans)) _
    rw [Ecma262.Runtime.CallableAudit.Traps.skip];exact checked.2
  · refine ⟨fun i k _ _ item mem => (later item mem).2 i k,?_⟩
    change persistentAbsence D (advance seen (.answer p q.method ans)) _
    rw [Ecma262.Runtime.CallableAudit.Traps.skip];exact absent
  · change (suggested seen (.answer p q.method ans) &&
      recommendationsFrom (advance seen (.answer p q.method ans)) (tail.map Invocation.event)) = true
    rw [denied.recommendations]
    cases q <;> cases ans <;> rfl
  intro item mem
  rcases List.mem_cons.mp mem with rfl|next
  · exact ordinary
  exact (safe _ next).2.1


private theorem retain (before : persistentAbsence δ seen first)
    (after : persistentAbsence δ ((first.map Invocation.event).foldl advance seen) tail)
    (held : ∀ item ∈ tail, ∀ i k, missingOK i k item.event) :
    persistentAbsence δ seen (first ++ tail) := by
  induction first generalizing seen with
  | nil => exact after
  | cons item rest ih =>
    refine ⟨?_,ih before.2 after⟩
    intro i k closed missing later mem
    change later ∈ (item :: rest) ++ tail at mem
    rcases List.mem_append.mp mem with prev|sub
    · exact before.1 i k closed missing later prev
    exact held _ sub i k

private theorem join (left : Trace r δ (fun _ => False) origin first h)
    (right : Trace r δ (fun _ => False) h tail last) :
    Trace r δ (fun _ => False) origin (first ++ tail) last := by
  induction left with
  | nil => exact right
  | cons ok _ ih => exact .cons ok (ih right)

/-- An actual active history may observe frozen keys or a closed
proxy before the revoking operation. Each later invocation of the
same identity is checked at its own heap. Revocation also survives
a throw from the trap itself or the saved-target validation. -/
theorem across (before : Trace r D (fun _ => False) origin first h)
    (link : Link opts origin p t u c) (inputs : ∀ item ∈ first, Input opts origin p u item.event)
    (route : Route D r h p t u rev fn q) (exec : realized r D (Switch h f p q ans))
    (after : Trace r D (fun _ => False) f tail last)
    (only : ∀ item ∈ tail, ProxyAudit.addressed p item.event)
    (permitted : revocable p) :
    let rest := Switch h f p q ans :: tail
    let whole := first ++ rest
    Trace r D (fun _ => False) origin whole last ∧ Verified D initial whole ∧
      Effect h f p t u rev ∧ Denied f tail last p rev ∧
      ∀ item ∈ rest, exoticTransition revocable item.before item.after := by
  intro rest whole
  obtain ⟨init,_,now,known⟩ := Traps.ecma_histories before link inputs
  obtain ⟨verified,eff,denied,safe⟩ := finish_history route now known exec after only permitted
  refine ⟨join before (.cons (.inl exec) after),⟨?_,?_,?_,?_⟩,eff,denied,fun _ mem => (safe _ mem).1⟩
  · exact (respects_append ..).mpr ⟨init.check,verified.check⟩
  · exact retain init.absent verified.absent (fun _ mem => (safe _ mem).2)
  · unfold whole
    rw [List.map_append,recommendations_append,init.recommendation,verified.recommendations];rfl
  intro item mem
  rcases List.mem_append.mp mem with prev|sub
  · exact init.forward _ prev
  exact verified.forward _ sub

end Ecma262.Runtime.CallableAudit.Revocation
