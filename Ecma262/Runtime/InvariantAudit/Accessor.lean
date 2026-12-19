module

public import Ecma262.Runtime.InvariantAudit.AccessorLedger

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

/-- A trace can alternate ordinary descriptor operations and inherited
or own accessor calls. Every completion, including a thrown value, must
carry all earlier non-extensibility and non-configurability observations
to subsequent calls. -/
structure HistoryResult (P : ObjectId → Prop) (δ : Dispatch) (seen : Ledger) (h : Heap)
    (trace : List Invocation) (f : Heap) : Prop where
  respects : Invariants.respects δ seen trace
  recommended : recommendationsFrom seen (trace.map Invocation.event) = true
  absent : persistentAbsence δ seen trace
  forward : ∀ i ∈ trace, ordinaryTransition i.before i.after
  earlier : ∀ t u j, h.objects t = some u → u.base.extensible = false →
    u.base.own j = none → ∀ later ∈ trace, missingOK t j later.event
  effects : Effects h f
  tracking : Tracked P ((trace.map Invocation.event).foldl advance seen) f

theorem histories {trace : List Invocation}
    (dispatch : Implements δ) (run : Trace r δ (fun _ => False) h trace f)
    (covered : ∀ i ∈ trace, Scope P δ i)
    (ok : Live P h) (ledger : Tracked P seen h) :
    HistoryResult P δ seen h trace f := by
  induction run generalizing seen with
  | nil =>
    exact ⟨⟨rfl,True.intro⟩,rfl,True.intro,by simp,by simp,.refl _,ledger⟩
  | @cons step tail finish first rest ih =>
    have now := checked dispatch (first.resolve_right id) (covered _ (.head _)) ok ledger
    have next := ih (fun i mem => covered i (.tail _ mem)) (now.move.live ok) now.next
    have earlier : ∀ i u j, step.before.objects i = some u → u.base.extensible = false →
        u.base.own j = none → ∀ later ∈ step :: tail, missingOK i j later.event := by
      intro i u j live closed miss later member
      rcases List.mem_cons.mp member with rfl|member
      · exact now.excluded i u j live closed miss
      obtain ⟨w,found,_,_,pres,_⟩ := now.move.objects live
      obtain ⟨still,_,no⟩ := pres.closed closed
      exact next.earlier i w j found still (no j miss) later member
    refine ⟨⟨?_,now.rule,next.respects.2⟩,?_,⟨?_,next.absent⟩,?_,earlier,
      now.move.trans next.effects,next.tracking⟩
    · exact Bool.and_eq_true_iff.mpr ⟨now.legal,next.respects.1⟩
    · exact Bool.and_eq_true_iff.mpr ⟨now.advice,next.recommended⟩
    · intro i j closed absent
      obtain ⟨w,live⟩ := reports_live absent.1
      have plain := (ok.atCell (ledger.closed closed) live).1
      exact earlier i w j live ((ledger.live live).closed closed)
        ((own dispatch live plain none).mp absent.1)
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact now.move.forward
      exact next.forward i mem

/-- Specialization to the public ECMAScript dispatch. No bounds on the
number of calls, objects or inherited lookups are needed. -/
theorem ecma_histories {trace : List Invocation}
    (r : Realm) (opts : ScriptSyntax.Options) (host : Host) (sort : Option Sort.Policy)
    (run : Trace r (ecmaDispatch r opts host sort) (fun _ => False) h trace f)
    (covered : ∀ i ∈ trace, Scope P (ecmaDispatch r opts host sort) i)
    (ok : Live P h) :
    HistoryResult P (ecmaDispatch r opts host sort) initial h trace f ∧
    ∀ o c, P o → f.objects o = some c →
      MethodTable r opts (ecmaDispatch r opts host sort) f o c (fun _ => False) := by
  have good := histories (ecma r opts host sort) run covered ok (seen := initial) (fun _ => .inl rfl)
  exact ⟨good,fun o c mem found =>
    table (ecma r opts host sort) r opts found ((good.effects.live ok).atCell mem found).1⟩


end Ecma262.Runtime.InvariantAudit.Accessors
