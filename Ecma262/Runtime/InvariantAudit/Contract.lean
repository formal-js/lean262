module

public import Ecma262.Runtime.InvariantAudit.Histories

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants

variable {r : Realm} {δ : Dispatch} {h f : Heap} {trace : List Invocation}

/-- For every ordinary history the input conditions follow directly
from the type of internal invocation. No output assumptions are used. -/
theorem conformance (dispatch : Implements δ) (plain : PlainHeap h)
    (run : Trace r δ (fun _ => False) h trace f) :
    Conforms (fun _ => True) δ initial h trace f :=
  histories dispatch run run.inputs plain (fun _ => .inl rfl)

/-- All actual traces at arbitrary length, including every prefix of
a longer run, satisfy the complete essential-method contract. -/
theorem essential_plain (dispatch : Implements δ) (plain : PlainHeap h) (r : Realm) :
    essentialInvariants r δ h := by
  intro trace f run
  have yes := conformance dispatch plain run
  exact ⟨yes.check,yes.absent⟩

theorem before_step {additional : Invocation → Prop} (run : Trace r δ additional h trace f)
    (step : Invocation) (mem : step ∈ trace) :
    ∃ part, Trace r δ additional h part step.before := by
  induction run with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,.nil⟩
    obtain ⟨part,pre⟩ := ih tail
    exact ⟨_,.cons first pre⟩

theorem reachable_plain (dispatch : Implements δ) (plain : PlainHeap h)
    (run : Trace r δ (fun _ => False) h trace f) : PlainHeap f := by
  intro t c live
  have good := (conformance dispatch plain run).live _ _ live True.intro
  exact ⟨good.1,good.2.1⟩

/-- The full object-behavior contract for a plain heap, with no additional
external interfaces. All plain methods have bodies. No unsupported use
or proxy revocation exception is needed. -/
theorem behavior (dispatch : Implements δ) (plain : PlainHeap h)
    (r : Realm) (opts : ScriptSyntax.Options) :
    ObjectBehaviors r opts δ h (fun _ => False) (fun _ => False) (fun _ _ {_} _ => False) := by
  refine ⟨essential_plain dispatch plain r,?_,?_⟩
  · intro trace f run t c live
    have good := (reachable_plain dispatch plain run t c live).1
    refine ⟨table dispatch r opts live good,?_⟩
    simp [exoticSlots,good.flavor]
  intro trace f run step mem
  refine ⟨(conformance dispatch plain run).forward step mem,?_⟩
  obtain ⟨_,pre⟩ := before_step run step mem
  intro t c live other
  have good := (reachable_plain dispatch plain pre t c live).1
  simp [exotic,ordinary,family,good.flavor,good.array] at other

theorem ecma_behavior (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (plain : PlainHeap h) :
    ObjectBehaviors r opts (ecmaDispatch r opts host sort) h
      (fun _ => False) (fun _ => False) (fun _ _ {_} _ => False) :=
  behavior (ecma r opts host sort) plain r opts

end Ecma262.Runtime.InvariantAudit
