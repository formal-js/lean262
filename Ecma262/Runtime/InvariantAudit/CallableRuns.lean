module

public import Ecma262.Runtime.InvariantAudit.CallableStore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

/-- A condition on the program executed by an ordinary function, before
conversion of internal native errors by the caller. No ledger is involved. -/
def Framed (P : ObjectId → Prop) (δ : Dispatch) (h : Heap) (p : Program α) : Prop :=
  ∀ g result, Runs δ h p g result → Effects P h g ∧ Host.normalOrThrow result = true

def Permit (P : ObjectId → Prop) (δ : Dispatch) (h : Heap) (o : ObjectId)
    (m : Method α) : Prop :=
  ∀ u p, h.objects o = some u → δ.body h.contexts o u m = some p → Framed P δ h p

theorem permit_call (live : h.objects o = some c) (kind : c.flavor = .function slots)
    (atHome : c.realm = some home) (compiled : compileFunction home slots opts = .ok code)
    (recv : Value) (args : List Value) :
    Permit P (engine r opts host sort) h o (.call recv args) ↔
      Framed P (engine r opts host sort) h (ordinaryCall home o slots code recv args) := by
  have defn := call_dispatch (r := r) (host := host) (sort := sort) (fn := o)
    kind atHome compiled h.contexts recv args
  refine ⟨fun ok => ok _ _ live defn,?_⟩
  intro frame u p hit result
  rw [live] at hit;cases hit;rw [defn] at result;cases result;exact frame

theorem permit_construct (live : h.objects o = some c) (kind : c.flavor = .function slots)
    (yes : c.constructor = true) (atHome : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok code)
    (args : List Value) (target : ObjectId) :
    Permit P (engine r opts host sort) h o (.construct args target) ↔
      Framed P (engine r opts host sort) h
        (ordinaryConstruct (caller r h.contexts) home o slots c.constructorKind code args target) := by
  have defn := construct_dispatch (r := r) (host := host) (sort := sort) (fn := o)
    kind yes atHome compiled h.contexts args target
  refine ⟨fun ok => ok _ _ live defn,?_⟩
  intro frame u p hit result
  rw [live] at hit;cases hit;rw [defn] at result;cases result;exact frame

def Published {β : Type} : Outcome β → Prop
  | .ok _ | .error (.thrown _) => True
  | _ => False

private def Allocation (h : Heap) : {β : Type} → Command β → Heap → Outcome β → Prop
  | _, .newObject _, after, out => Extends h after ∧ ∃ id, out = .ok id
  | _, _, _, _ => True

private theorem allocation {op : Command α} {ans : Outcome α} (step : Executes δ h op f ans) :
    Allocation h op f ans := by
  cases step <;> try exact True.intro
  case alloc fresh => exact ⟨.alloc fresh _,_,rfl⟩

theorem invoke_safe {res : Outcome α} (safe : Permit P δ h o m)
    (run : Runs δ h (exposeThrow r (invoke o m)) f res) : Effects P h f ∧ Published res := by
  cases run with
  | step exec next =>
    rename_i g out
    cases exec with
    | invoke found defined code =>
      obtain ⟨effect,allowed⟩ := safe _ _ found defined _ _ code
      cases out with
      | ok => cases next;exact ⟨effect,True.intro⟩
      | error e =>
        cases e with
        | returned => contradiction
        | thrown => cases next;exact ⟨effect,True.intro⟩
        | fault =>
          cases next with
          | step make done =>
            obtain ⟨grow,_,rfl⟩ := allocation make
            cases done
            exact ⟨.thenDo effect (.grow grow),True.intro⟩

end Ecma262.Runtime.InvariantAudit.Callable
