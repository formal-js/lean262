module

public import Ecma262.Runtime.BufferGrowth.Retry
public import Ecma262.Runtime.Sharing.Visibility

@[expose] public section

namespace Ecma262.Runtime.BufferGrowth
open ReferenceRecords
open WeakConstructors (enter)
open BufferPublic (Link publicCall receiver)
open BufferConstructors (Record)
open Sharing Sharing.Grow
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h startHeap mid base final : Heap} {δ : Dispatch} {args : List Value}
  {o fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {access : SharedAccess}
  {c : Cell} {i len n cap size k : Nat} {b : BufferSlots} {msg : Payload} {req : Request}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory (Execution Rel)
variable {E : Type} {x : Execution E} {mo : Rel E} {a d : E}
  {logs : Nat → List MemoryEntry} {agent t j last : Nat} {reads : List Nat}

theorem Reads.adjacent (steps : Reads δ req h k reads last)
    (left : (k :: reads)[t]? = some n) (right : (k :: reads)[t+1]? = some j) :
    n < 2^64 ∧ j < 2^64 ∧ n ≠ j := by
  induction steps generalizing t with
  | last => simp at right
  | retry fits _ _ _ diff more ih =>
    cases t
    · simp only [List.getElem?_cons_zero,Option.some.injEq,List.getElem?_cons_succ] at left right
      subst n; subst j
      exact ⟨fits,more.first,Ne.symm diff⟩
    · exact ih left right

/-- Unlike an unconstrained local choice of read bytes, a changed
length in a valid memory execution needs a different intervening
sequentially consistent update. This uses the usual length-block
invariant: a full initialization store happens before the read, and the
only possible sources are full updates and byte initialization events. -/
theorem intervening (valid : x.Valid) (order : x.memoryOrder mo)
    (first : (lengthRead req.block .sc (req.raw n)).matchesEvent x a)
    (second : (lengthRead req.block .sc (req.raw j)).matchesEvent x d)
    (ao : x.agentOrder a d) (src : LengthSources x a req.block)
    (dst : LengthSources x d req.block)
    (fit : n < 2^64) (small : j < 2^64) (diff : n ≠ j) :
    ∃ w, (x.event w).writes ∧ Update x req.block w ∧ mo a w ∧ mo w d ∧
      Growth.written x req.block req.little w = some j := by
  obtain ⟨ev,bytes⟩ := first
  obtain ⟨ev',bytes'⟩ := second
  change x.event a = .read ⟨req.block,0,8⟩ true true at ev
  change x.event d = .read ⟨req.block,0,8⟩ true true at ev'
  have before : mo a d := order.2.1 _ _ (.edge (.inl ao))
  have full := fun w h => full_updates (w := w) valid ev src h
  have full' := fun w h => full_updates (w := w) valid ev' dst h
  obtain ⟨u,mem,chosen,_,latest⟩ := Execution.latest (a := a) (r := ⟨req.block,0,8⟩) valid
    (by rw [ev]; trivial) (by rw [ev]; rfl) (Nat.succ_pos 7) (by rw [ev]; trivial)
    (by rw [ev]; trivial) full
  obtain ⟨w,found,choice,_,newest⟩ := Execution.latest (a := d) (r := ⟨req.block,0,8⟩) valid
    (by rw [ev']; trivial) (by rw [ev']; rfl) (Nat.succ_pos 7) (by rw [ev']; trivial)
    (by rw [ev']; trivial) full'
  have value : x.produced w = req.raw j := choice.symm.trans (bytes' trivial)
  have ne : w ≠ u := by
    rintro rfl
    exact diff ((req.inj fit small).mp ((bytes trivial).symm.trans (chosen.trans value)))
  have writes {y z : E} (hit : y ∈ x.sources z)
      (event : x.event z = .read ⟨req.block,0,8⟩ true true) : (x.event y).writes := by
    obtain ⟨idx,atIndex⟩ := List.mem_iff_getElem?.mp hit
    exact ((valid.sourcesOk _ ⟨req.block,0,8⟩ (by rw [event]; trivial)
      (by rw [event]; rfl)).2.2 _ _ atIndex).1
  have wrote := writes found ev'
  obtain ⟨ua,old⟩ := latest mo order
  obtain ⟨wd,new⟩ := newest mo order
  have tr := order.1.1.2
  have uw := (new u (writes mem ev) (full u mem).2.2.1 (full u mem).1
    (tr _ _ _ ua before)).resolve_left (Ne.symm ne)
  have notRead : a ≠ w := by rintro rfl; rw [ev] at wrote; contradiction
  have aw := (order.1.2 _ _ notRead).resolve_right fun wa =>
    order.1.1.1 u (tr _ _ _ uw ((old w wrote (full' w found).2.2.1
      (full' w found).1 wa).resolve_left ne))
  refine ⟨w,wrote,full' w found,aw,wd,?_⟩
  rw [write_value (full' w found),value]
  exact congrArg some (req.decode small)

theorem retry_interference (steps : Reads δ req h k reads last)
    (left : (k :: reads)[t]? = some n) (right : (k :: reads)[t+1]? = some j)
    (generated : Generated x logs) (valid : x.Valid)
    (logged : logs agent = head ++ events req (k :: reads) ++ tail)
    (sources : ∀ e, x.agent e = agent → x.index e = head.length + t ∨
      x.index e = head.length + (t + 1) → LengthSources x e req.block)
    (order : x.memoryOrder mo) :
    ∃ a d w, x.agent a = agent ∧ x.index a = head.length + t ∧
      x.agent d = agent ∧ x.index d = head.length + (t + 1) ∧
      x.agent w ≠ agent ∧ (x.event w).writes ∧ Update x req.block w ∧ mo a w ∧ mo w d ∧
      Growth.written x req.block req.little w = some j := by
  obtain ⟨fit,small,diff⟩ := steps.adjacent left right
  have atEntry {t v : Nat} (pos : (k :: reads)[t]? = some v) :
      (logs agent)[head.length + t]? = some (lengthRead req.block .sc (req.raw v)) := by
    have bound : t < (events req (k :: reads)).length := by
      simpa [events] using (List.getElem?_eq_some_iff.mp pos).choose
    rw [logged,List.append_assoc,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left bound]
    rw [events,List.getElem?_map,pos]; rfl
  obtain ⟨a,ag,pa,ev⟩ := generated.emitted _ _ _ (atEntry left)
  obtain ⟨d,ag',pd,ev'⟩ := generated.emitted _ _ _ (atEntry right)
  have ao : x.agentOrder a d := ⟨ag.trans ag'.symm,by omega⟩
  obtain ⟨w,wrote,upd,aw,wd,val⟩ := intervening valid order ev ev' ao
    (sources a ag (.inl pa)) (sources d ag' (.inr pd)) fit small diff
  refine ⟨a,d,w,ag,pa,ag',pd,?_,wrote,upd,aw,wd,val⟩
  intro belongs
  have forward {p q : E} (pq : mo p q) (same : x.agent p = x.agent q) : x.index p < x.index q := by
    rcases Nat.lt_trichotomy (x.index p) (x.index q) with lt|eq|gt
    · exact lt
    · cases x.unique _ _ same eq; exact False.elim (order.1.1.1 _ pq)
    · exact False.elim (order.1.1.1 p (order.1.1.2 _ _ _ pq
        (order.2.1 _ _ (.edge (.inl ⟨same.symm,gt⟩)))))
  have := forward aw (ag.trans belongs.symm)
  have := forward wd (belongs.trans ag'.symm)
  omega

end Ecma262.Runtime.BufferGrowth
