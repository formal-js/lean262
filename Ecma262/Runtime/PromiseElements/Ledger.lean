module

public import Ecma262.Runtime.PromiseElements.Transition

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

structure Delivery where
  gate : RecordId
  index : Nat
  reject : Bool
  value : Value

/-- A finite sequence of actual element bodies. For a public closure
the corresponding body and call frame are identified by `invoked`. -/
inductive Flight (δ : Dispatch) (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) : Heap → List Delivery → Heap → Prop where
  | nil : Flight δ r kind cap results h [] h
  | cons {d : Delivery}
      (run : Runs δ h (promiseElement r kind cap results d.gate d.index d.reject d.value)
        mid (.ok .undefined))
      (more : Flight δ r kind cap results mid ds f) :
      Flight δ r kind cap results h (d :: ds) f

def Applied (r : Realm) (kind : Combinator) (f : Heap) (d : Delivery) (xs : List Value) :=
  ∃ x, xs[d.index]? = some x ∧
    (if kind = .allSettled then ∃ o, x = .object o ∧ f.objects o = some (result r d.reject d.value)
     else x = d.value)

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {cap : PromiseCapability} {kind : Combinator} {results : RecordId}
    {items : List Value} {ds : List Delivery} {n : Nat}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- For first deliveries in *any* order while at least one count is
reserved, the final list is ordered by registration, not call time.
All used gates stay closed. Other slots, records and live objects survive.
This applies in particular when the only remaining count is the initial
iterator sentinel. No purity of eventual resolve or reject is needed. -/
theorem Flight.booked (calls : Flight dispatch r kind cap results h ds f)
    (live : h.promiseRecords results = some (.results items (ds.length + n + 1)))
    (gates : (ds.map Delivery.gate).Nodup) (indices : (ds.map Delivery.index).Nodup)
    (ok : ∀ d ∈ ds, h.promiseRecords d.gate = some (.called false) ∧ d.index < items.length) :
    ∃ finalItems, f.promiseRecords results = some (.results finalItems (n+1)) ∧
      finalItems.length = items.length ∧
      (∀ j, j ∉ ds.map Delivery.index → finalItems[j]? = items[j]?) ∧
      (∀ d ∈ ds, f.promiseRecords d.gate = some (.called true) ∧ Applied r kind f d finalItems) ∧
      (∀ j, j ≠ results → j ∉ ds.map Delivery.gate → f.promiseRecords j = h.promiseRecords j) ∧
      (∀ o c, h.objects o = some c → f.objects o = some c) := by
  induction calls generalizing items with
  | nil =>
    simp only [List.length_nil,Nat.zero_add] at live
    exact ⟨_,live,rfl,fun _ _ => rfl,by simp,fun _ _ _ => rfl,fun _ _ p => p⟩
  | @cons h mid rest f d run more ih =>
    simp only [List.map_cons,List.nodup_cons] at gates indices
    obtain ⟨unused,valid⟩ := ok d (.head _)
    rw [List.length_cons,show rest.length+1+n+1 = rest.length+n+2 by omega] at live
    obtain ⟨made,x,step,rfl,_⟩ := (pending unused live valid).mp run
    obtain ⟨records,_,objects,produced⟩ := item_frame step
    have ne := separate unused live
    let after := updated made results items d.index x (rest.length+n+1)
    have cleared : ∀ j, j ≠ results → j ≠ d.gate → after.promiseRecords j = h.promiseRecords j := by
      intro j jr jg
      simp only [after,updated,store,ite_eq_right jr,records,reserve,ite_eq_right jg]
    have spent : after.promiseRecords d.gate = some (.called true) := by
      simp only [after,updated,store,ite_eq_right ne,records,reserve,ite_true]
    have tail : ∀ a ∈ rest, after.promiseRecords a.gate = some (.called false) ∧
        a.index < (items.set d.index x).length := by
      intro a mem
      obtain ⟨before,lt⟩ := ok a (.tail _ mem)
      have diff : a.gate ≠ d.gate := by
        intro eq
        exact gates.1 (eq ▸ List.mem_map_of_mem (f := Delivery.gate) mem)
      rw [cleared a.gate (separate before live) diff,List.length_set]
      exact ⟨before,lt⟩
    obtain ⟨ys,found,len,unchanged,filled,other,kept⟩ :=
      ih (stored ..) gates.2 indices.2 tail
    refine ⟨ys,found,len.trans (List.length_set ..),?_,?_,?_,?_⟩
    · intro j missing
      simp only [List.map_cons,List.mem_cons,not_or] at missing
      rw [unchanged j missing.2,List.getElem?_set_ne (Ne.symm missing.1)]
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|later
      · refine ⟨(other a.gate ne gates.1).trans spent,x,?_,?_⟩
        · rw [unchanged a.index indices.1,List.getElem?_set_self valid]
        · split at produced
          next yes =>
            obtain ⟨o,eq,_,present⟩ := produced
            rw [ite_eq_left yes]
            exact ⟨o,eq,kept _ _ present⟩
          next no => exact (ite_eq_right no).symm ▸ produced.2
      · exact filled _ later
    · intro j jr missing
      simp only [List.map_cons,List.mem_cons,not_or] at missing
      exact (other j jr missing.2).trans (cleared j jr missing.1)
    · exact fun o c was => kept o c (objects o c was)

theorem Flight.append_iff {δ : Dispatch} {tail : List Delivery} :
    Flight δ r kind cap results h (ds ++ tail) f ↔
      ∃ mid, Flight δ r kind cap results h ds mid ∧ Flight δ r kind cap results mid tail f := by
  induction ds generalizing h with
  | nil =>
    constructor
    · exact fun go => ⟨_,.nil,go⟩
    · rintro ⟨_,p,q⟩
      cases p
      exact q
  | cons d ds ih =>
    rw [List.cons_append]
    constructor
    · intro p
      cases p with
      | cons run more =>
        obtain ⟨_,a,b⟩ := ih.mp more
        exact ⟨_,.cons run a,b⟩
    · rintro ⟨_,p,q⟩
      cases p with
      | cons run more => exact .cons run (ih.mpr ⟨_,more,q⟩)

/-- A repeated delivery, possibly through the *opposite* handler and
with a different argument, is erasable after this prefix. The suffix
is arbitrary and may include the last remaining callback. -/
theorem Flight.erase {tail : List Delivery} {d a : Delivery}
    (live : h.promiseRecords results = some (.results items (ds.length + n + 1)))
    (gates : (ds.map Delivery.gate).Nodup) (indices : (ds.map Delivery.index).Nodup)
    (ok : ∀ b ∈ ds, h.promiseRecords b.gate = some (.called false) ∧ b.index < items.length)
    (seen : a ∈ ds) (shared : d.gate = a.gate) :
    Flight dispatch r kind cap results h (ds ++ d :: tail) f ↔
      Flight dispatch r kind cap results h (ds ++ tail) f := by
  rw [append_iff,append_iff (tail := tail)]
  apply exists_congr
  intro mid
  apply and_congr_right
  intro before
  obtain ⟨_,_,_,_,recorded,_⟩ := before.booked live gates indices ok
  have spent := (recorded a seen).1
  rw [←shared] at spent
  constructor
  · intro p
    cases p with
    | cons first later =>
      obtain ⟨rfl,_⟩ := (repeat_call spent).mp first
      exact later
  · exact fun q => .cons ((repeat_call spent).mpr ⟨rfl,rfl⟩) q

/-- A sequence that completes all registered elements synchronously
does not call the capability yet. Releasing the sentinel now passes
precisely the registration-ordered list to settlement. -/
theorem Flight.exhausted (calls : Flight dispatch r kind cap results h ds f)
    (live : h.promiseRecords results = some (.results items (ds.length + 1)))
    (gates : (ds.map Delivery.gate).Nodup) (indices : (ds.map Delivery.index).Nodup)
    (ok : ∀ d ∈ ds, h.promiseRecords d.gate = some (.called false) ∧ d.index < items.length) :
    ∃ ys, f.promiseRecords results = some (.results ys 1) ∧
      (∀ d ∈ ds, Applied r kind f d ys) ∧
      ∀ z out, Runs dispatch f (PromiseCombinators.decrement r kind cap results none) z out ↔
        Runs dispatch (store f results (.results ys 0)) (PromiseCombinators.settle r kind cap ys)
          z out := by
  obtain ⟨ys,record,_,_,done,_⟩ := calls.booked (n := 0) live gates indices ok
  refine ⟨ys,record,fun d mem => (done d mem).2,?_⟩
  intro z out
  rw [sentinel (remaining := 0) (TemplateAudit.ecma initial opts host policy) record,
    afterCount,ite_eq_left rfl,←run_settle (TemplateAudit.ecma initial opts host policy)]
  rfl

end Ecma262.Runtime.PromiseElements
