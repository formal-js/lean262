module

public import Ecma262.Runtime.PromiseElements.Element

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {δ : Dispatch} {h f : Heap} {cap : PromiseCapability} {kind : Combinator} {results gate : RecordId}
    {index remaining : Nat} {items : List Value} {reject : Bool} {v : Value} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def reserve (h : Heap) (gate : RecordId) := store h gate (.called true)

/-- Claim the gate before building a result object or trying to settle.
For allSettled this same write excludes the opposite handler as well. -/
theorem first_call (unused : h.promiseRecords gate = some (.called false)) :
    Runs dispatch h (promiseElement r kind cap results gate index reject v) f out ↔
      ∃ mid x, item r kind reject v (reserve h gate) mid (.ok x) ∧
        Runs dispatch mid (PromiseCombinators.decrement r kind cap results (some (index,x))) f out := by
  rw [←run,run_element]
  unfold element
  have ok : lookup gate h = success (.called false) h := by
    funext a b
    simp [lookup,unused,success]
  have eq {k : PromiseRecord → Effect Value} :
      followed (lookup gate) k h f out ↔ k (.called false) h f out := by
    rw [←followed_success (.called false) k]
    simp only [followed,ok]
  rw [eq]
  simp only [update_iff unused]
  simp only [←run_decrement (TemplateAudit.ecma initial opts host policy)]
  constructor
  · rintro (⟨_,_,got,tail⟩|⟨_,bad,_⟩)
    · exact ⟨_,_,got,tail⟩
    · unfold item at bad
      split at bad <;> simp [snapshot,success] at bad
  · rintro ⟨_,_,got,tail⟩;exact .inl ⟨_,_,got,tail⟩

theorem item_frame {mid : Heap} {x : Value} (made : item r kind reject v h mid (.ok x)) :
    mid.promiseRecords = h.promiseRecords ∧ mid.contexts = h.contexts ∧
    (∀ o c, h.objects o = some c → mid.objects o = some c) ∧
    (if kind = .allSettled then
      ∃ o, x = .object o ∧ h.objects o = none ∧ mid.objects o = some (result r reject v)
     else mid = h ∧ x = v) := by
  unfold item at made
  split at made
  next yes =>
    obtain ⟨o,free,rfl,eq⟩ := made
    cases eq
    rw [ite_eq_left yes]
    refine ⟨rfl,rfl,?_,o,rfl,free,Heap.get_set ..⟩
    intro i c found
    have ne : i ≠ o := by intro e; subst i; rw [free] at found;cases found
    simp only [publish,Heap.get_other _ _ _ _ ne,found]
  next no =>
    obtain ⟨rfl,eq⟩ := made
    rw [ite_eq_right no]
    exact ⟨rfl,rfl,fun _ _ p => p,rfl,Except.ok.inj eq⟩

theorem separate (unused : h.promiseRecords gate = some (.called false))
    (found : h.promiseRecords results = some (.results items (remaining+1))) : gate ≠ results := by
  rintro rfl
  rw [unused] at found
  cases found

def updated (h : Heap) (results : RecordId) (items : List Value)
    (index : Nat) (x : Value) (remaining : Nat) :=
  store h results (.results (items.set index x) remaining)

/-- Both directions, including arbitrary abrupt completions of the
final capability call. Result order depends solely on the captured
index, even when delivery order differs from input order. -/
theorem transition (unused : h.promiseRecords gate = some (.called false))
    (found : h.promiseRecords results = some (.results items (remaining+1)))
    (valid : index < items.length) :
    Runs dispatch h (promiseElement r kind cap results gate index reject v) f out ↔
      ∃ mid x, item r kind reject v (reserve h gate) mid (.ok x) ∧
        afterCount dispatch r kind cap (items.set index x) remaining
          (updated mid results items index x remaining) f out := by
  rw [first_call unused]
  apply exists_congr; intro mid
  apply exists_congr; intro x
  apply and_congr_right; intro made
  have same : mid.promiseRecords results = some (.results items (remaining+1)) := by
    rw [(item_frame made).1]
    simp only [reserve,store,ite_eq_right (separate unused found).symm,found]
  exact entry (TemplateAudit.ecma initial opts host policy) same valid

theorem pending (unused : h.promiseRecords gate = some (.called false))
    (found : h.promiseRecords results = some (.results items (remaining+2)))
    (valid : index < items.length) :
    Runs dispatch h (promiseElement r kind cap results gate index reject v) f out ↔
      ∃ mid x, item r kind reject v (reserve h gate) mid (.ok x) ∧
        f = updated mid results items index x (remaining+1) ∧ out = .ok .undefined := by
  rw [transition unused found valid]
  simp only [afterCount,Nat.succ_ne_zero,ite_false,success]

theorem last (unused : h.promiseRecords gate = some (.called false))
    (found : h.promiseRecords results = some (.results items 1)) (valid : index < items.length) :
    Runs dispatch h (promiseElement r kind cap results gate index reject v) f out ↔
      ∃ mid x, item r kind reject v (reserve h gate) mid (.ok x) ∧
        Runs dispatch (updated mid results items index x 0)
          (PromiseCombinators.settle r kind cap (items.set index x)) f out := by
  rw [transition (remaining := 0) unused found valid]
  simp only [afterCount,ite_true,←run_settle (TemplateAudit.ecma initial opts host policy),run]

end Ecma262.Runtime.PromiseElements
