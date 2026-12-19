module

public import Ecma262.Runtime.ObjectInheritance.Scan
public import Ecma262.Runtime.ObjectInheritance.Effects

@[expose] public section

namespace Ecma262.Runtime.ObjectInheritance
open Invariants Invariants.Prototypes ReferenceRecords
open WeakConstructors (enter)
open ObjectPublic (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r initial : Realm} {h f : Heap} {o i fn : ObjectId} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {parent : Option ObjectId} {b : Bool}
local notation "δ" => ecmaDispatch initial opts host policy

def updated (h : Heap) (o : ObjectId) (c : Cell) (parent : Option ObjectId) :=
  h.set o {c with base := {c.base with prototype := parent}}

inductive Choice (host : Host) (h : Heap) (o : ObjectId) (c : Cell) (p : Option ObjectId) :
    Heap → Bool → Prop
  | unchanged (same : c.base.prototype = p) : Choice host h o c p h true
  | locked (diff : c.base.prototype ≠ p) (closed : c.base.extensible = false) :
    Choice host h o c p h false
  | cycle (diff : c.base.prototype ≠ p) (allowed : c.base.extensible = true)
      (found : Scan host h o p true) : Choice host h o c p h false
  | accept (diff : c.base.prototype ≠ p) (allowed : c.base.extensible = true)
      (clear : Scan host h o p false) : Choice host h o c p (updated h o c p) true

theorem test_result (live : h.objects o = some c) :
    Runs δ h (test o c parent) f out ↔
      (Scan host h o parent true ∧ f = h ∧ out = .ok false) ∨
      (Scan host h o parent false ∧ f = updated h o c parent ∧ out = .ok true) := by
  rw [test,Conventions.question_iff]
  constructor
  · rintro (⟨_,b,seek,thenDo⟩|⟨_,seek,_⟩)
    · obtain ⟨(_|_),scan,rfl,e⟩ := probe_iff.mp seek
      · cases e; exact .inr ⟨scan,(update_iff live).mp thenDo⟩
      · cases e; exact .inl ⟨scan,constant.mp thenDo⟩
    · obtain ⟨_,_,_,e⟩ := probe_iff.mp seek
      contradiction
  · rintro (⟨scan,res⟩|⟨scan,res⟩)
    · exact .inl ⟨_,_,scan.realize.mpr ⟨rfl,rfl⟩,constant.mpr res⟩
    · exact .inl ⟨_,_,scan.realize.mpr ⟨rfl,rfl⟩,(update_iff live).mpr res⟩

/-- All ordinary SetPrototypeOf executions, including incomplete heaps
and cyclic proposals. No precondition of finite prototype chains. -/
theorem ordinary (live : h.objects o = some c) :
    Runs δ h (ordinarySetPrototypeOf o c parent) f out ↔
      ∃ b, Choice host h o c parent f b ∧ out = .ok b := by
  constructor
  · intro steps
    by_cases diff : c.base.prototype = parent
    · unfold ordinarySetPrototypeOf at steps; rw [ite_eq_left diff] at steps
      obtain ⟨rfl,rfl⟩ := constant.mp steps
      exact ⟨_,.unchanged diff,rfl⟩
    cases allowed : c.base.extensible
    · unfold ordinarySetPrototypeOf at steps; rw [ite_eq_right diff,allowed] at steps
      obtain ⟨rfl,rfl⟩ := constant.mp steps
      exact ⟨_,.locked diff allowed,rfl⟩
    · rw [change_eq diff allowed,test_result live] at steps
      rcases steps with ⟨hit,rfl,rfl⟩|⟨clear,rfl,rfl⟩
      · exact ⟨_,.cycle diff allowed hit,rfl⟩
      · exact ⟨_,.accept diff allowed clear,rfl⟩
  · rintro ⟨b,choice,rfl⟩
    cases choice with
    | unchanged same =>
      unfold ordinarySetPrototypeOf; rw [ite_eq_left same]; exact .done
    | locked diff closed =>
      unfold ordinarySetPrototypeOf; rw [ite_eq_right diff,closed]; exact .done
    | cycle diff allowed hit =>
      rw [change_eq diff allowed,test_result live]
      exact .inl ⟨hit,rfl,rfl⟩
    | accept diff allowed clear =>
      rw [change_eq diff allowed,test_result live]
      exact .inr ⟨clear,rfl,rfl⟩

theorem Scan.transfer (scan : Scan host h o parent b) (same : f.objects = h.objects) :
    Scan host f o parent b := by
  induction scan with
  | root => exact .root
  | hit live => exact .hit (same.symm ▸ live)
  | boundary live diff over => exact .boundary (same.symm ▸ live) diff over
  | more live diff reader _ ih => exact .more (same.symm ▸ live) diff reader ih

theorem Choice.entered (choice : Choice host h o c parent f b) :
    Choice host (enter h r fn) o c parent (enter f r fn) b := by
  cases choice with
  | unchanged same => exact .unchanged same
  | locked diff closed => exact .locked diff closed
  | cycle diff allowed hit => exact .cycle diff allowed (hit.transfer rfl)
  | accept diff allowed clear => exact .accept diff allowed (clear.transfer rfl)

theorem Choice.restore (choice : Choice host (enter h r fn) o c parent f b) :
    Choice host h o c parent {f with contexts := h.contexts} b := by
  cases choice with
  | unchanged same => exact .unchanged same
  | locked diff closed => exact .locked diff closed
  | cycle diff allowed hit => exact .cycle diff allowed (hit.transfer rfl)
  | accept diff allowed clear => exact .accept diff allowed (clear.transfer rfl)

end Ecma262.Runtime.ObjectInheritance
