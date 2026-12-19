module

public import Ecma262.Runtime.IteratorConsumeAudit.Prefix
public import Ecma262.Runtime.ObjectLists.Array
public import Ecma262.Runtime.DestructuringAudit.Fresh.History

@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords
open ArgumentAudit (stepValue Collect run_list)
open ForOfAudit (fromObject run_direct)
open DestructuringAudit.Fresh
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000

variable {δ : Dispatch} {r : Realm} {h mid f : Heap} {it : IteratorRecord}
    {recv : Value} {obj o : ObjectId} {out : Outcome Value} {vs : List Value}

theorem collected {saved : List Value} {ans : Outcome (List Value)} :
    Collect δ r it saved h f ans ↔
      ∃ xs mid, Reads δ r it h xs mid ∧
        ((stepValue δ r it mid f (.ok none) ∧ ans = .ok (saved ++ xs)) ∨
         (∃ e, stepValue δ r it mid f (.error e) ∧ ans = .error e)) := by
  constructor
  · intro go
    induction go with
    | done last => exact ⟨[],_,.nil,.inl ⟨last,by simp⟩⟩
    | error fail => exact ⟨[],_,.nil,.inr ⟨_,fail,rfl⟩⟩
    | yield get _ ih =>
      obtain ⟨_,_,more,tail⟩ := ih
      exact ⟨_,_,.cons get more,by simpa only [List.append_assoc,List.singleton_append] using tail⟩
  · rintro ⟨_,_,reads,terminal⟩
    induction reads generalizing saved with
    | nil =>
      simp only [List.append_nil] at terminal
      rcases terminal with ⟨last,rfl⟩|⟨_,fail,rfl⟩
      · exact .done last
      · exact .error fail
    | cons first rest ih =>
      apply Collect.yield first
      apply ih
      simpa only [List.append_assoc,List.singleton_append] using terminal

def toArray (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  match recv with
  | .object obj => followed (fromObject δ obj) fun it =>
    followed (Collect δ r it []) fun items =>
    followed (ObjectLists.array r items) fun id => success (.object id)
  | _ => ReferenceRecords.failure .typeError

theorem run_array (arrays : TemplateAudit.Arrays δ) :
    run δ (IteratorFn.toArray r recv) = toArray δ r recv := by
  cases recv <;> simp only [IteratorFn.toArray,toArray,requireObject,Bind.bind,pure,
    run_bind,run_done,run_raise,followed_failure,followed_success,run_direct,
    run_list,ObjectLists.run_array arrays]

theorem array_result {v : Value} :
    toArray δ r (.object obj) h f (.ok v) ↔
      ∃ a next xs b z id,
        method δ obj (.get (key "next") (.object obj)) h a (.ok next) ∧
        Reads δ r ⟨obj,next,false⟩ a xs b ∧
        stepValue δ r ⟨obj,next,false⟩ b z (.ok none) ∧
        ObjectLists.array r xs z f (.ok id) ∧ v = .object id := by
  simp only [toArray,fromObject,ArgumentAudit.followed_assoc,followed_success]
  simp only [followed_ok,success]
  constructor
  · rintro ⟨_,_,get,_,_,read,_,_,arr,rfl,eq⟩
    cases eq
    obtain ⟨_,_,more,(⟨last,eq⟩|⟨_,_,bad⟩)⟩ := collected.mp read
    · cases eq;exact ⟨_,_,_,_,_,_,get,more,last,arr,rfl⟩
    · cases bad
  · rintro ⟨_,_,xs,_,_,_,get,read,last,arr,rfl⟩
    exact ⟨_,_,get,_,xs,collected.mpr ⟨_,_,read,.inl ⟨last,rfl⟩⟩,_,_,arr,rfl,rfl⟩

theorem array_error {err : Abrupt} :
    toArray δ r (.object obj) h f (.error err) ↔
      method δ obj (.get (key "next") (.object obj)) h f (.error err) ∨
      ∃ a next xs b,
        method δ obj (.get (key "next") (.object obj)) h a (.ok next) ∧
        Reads δ r ⟨obj,next,false⟩ a xs b ∧
        stepValue δ r ⟨obj,next,false⟩ b f (.error err) := by
  simp only [toArray,fromObject,ArgumentAudit.followed_assoc,followed_success]
  simp only [followed_error]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_,read,(go|⟨_,_,_,⟨_,_,eq,_⟩|⟨_,_,_,_,eq⟩⟩)⟩ <;> try contradiction
    obtain ⟨_,_,more,(⟨_,eq⟩|⟨_,bad,eq⟩)⟩ := collected.mp go <;> cases eq
    exact ⟨_,_,_,_,read,more,bad⟩
  · rintro ⟨_,_,_,_,read,more,bad⟩
    exact ⟨_,_,read,.inl (collected.mpr ⟨_,_,more,.inr ⟨_,bad,rfl⟩⟩)⟩

/-- List order determines the writes. All lengths and all permitted
decimal spellings are covered, including repeated keys after rounding.
The last such write defines the final value at each non-length key. -/
theorem writes {c : Cell} {i : Nat} (place : ObjectLists.Placed o h c i vs f)
    (found : h.objects o = some c) (ready : Ready c (lengthAfter i)) :
    ∃ d log, f.objects o = some d ∧ log.map Prod.snd = vs ∧
      (∀ (j : Nat) (ok : j < log.length), Number.ToString (Number.ofInt (i+j : Nat)) decimal log[j].1) ∧
      Contents c d i log := by
  induction vs generalizing h c i with
  | nil =>
    rw [ObjectLists.Placed] at place
    subst f
    exact ⟨c,[],found,rfl,by simp,.base ready⟩
  | cons x xs ih =>
    rw [ObjectLists.Placed] at place
    obtain ⟨s,format,place⟩ := place
    have next := (ready.install format x).ready
    rw [next_length] at next
    obtain ⟨d,log,seen,vals,spelling,contents⟩ := ih place (Heap.get_set ..) next
    refine ⟨d,(s,x)::log,seen,by simp [vals],?_,Contents.extend ready format contents⟩
    intro j ok
    cases j with
    | zero => exact format
    | succ j =>
      rw [List.getElem_cons_succ,show i+(j+1) = i+1+j by omega]
      exact spelling j (by simpa using ok)

theorem shape {v : Value} (go : toArray δ r (.object obj) h f (.ok v)) :
    ∃ a next xs b z id d log,
      method δ obj (.get (key "next") (.object obj)) h a (.ok next) ∧
      Reads δ r ⟨obj,next,false⟩ a xs b ∧ stepValue δ r ⟨obj,next,false⟩ b z (.ok none) ∧
      v = .object id ∧ z.objects id = none ∧ f.objects id = some d ∧
      Ready d (min xs.length (2^32-1)) ∧ d.base.prototype = some r.arrayProto ∧
      log.map Prod.snd = xs ∧
      (∀ (j : Nat) (ok : j < log.length), Number.ToString (Number.ofInt j) decimal log[j].1) ∧
      Contents (ArrayInstances.initial r 0) d 0 log := by
  obtain ⟨_,_,xs,_,_,_,read,more,last,arr,rfl⟩ := array_result.mp go
  obtain ⟨_,free,eq,placed⟩ := arr
  cases eq
  obtain ⟨d,log,seen,vals,keys,data⟩ := writes placed (Heap.get_set ..) (ready_new _)
  have len : log.length = xs.length := by rw [←vals,List.length_map]
  refine ⟨_,_,xs,_,_,_,d,log,read,more,last,rfl,free,seen,?_,data.proto,vals,?_,data⟩
  · simpa only [Nat.zero_add,len,lengthAfter] using data.ready
  · simpa only [Nat.zero_add] using keys

end Ecma262.Runtime.IteratorConsumeAudit
