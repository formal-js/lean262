module

public import Ecma262.Runtime.PromiseIteration.Perform
public import Ecma262.Runtime.PromiseIteration.Finish

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open ArgumentAudit (stepValue)
open PromiseElements (subscribe withResults)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h m f : Heap}
    {kind : Combinator} {ctor resolve : ObjectId} {cap : PromiseCapability}
    {results : RecordId} {i j : Nat} {v : Value} {items : List Value}
    {visit : Visitor σ} {endStep : Effect Value} {s t : σ} {reply : Reply}

/-- A successful counted subscription cannot skip an index or reuse an
index. This fact does not depend on the state left by arbitrary code
in resolve, the getter for then, or then itself. -/
theorem index_next (act : subscribe δ r kind ctor cap resolve results i v h f (.ok j)) :
    j = i+1 := by
  obtain ⟨_,record,_,first⟩ := followed_ok.mp act
  cases record <;> try exact False.elim first
  obtain ⟨_,_,_,thenResolve⟩ := followed_ok.mp first
  obtain ⟨_,_,_,make⟩ := followed_ok.mp thenResolve
  obtain ⟨_,_,_,check⟩ := followed_ok.mp make
  obtain ⟨_,record,_,second⟩ := followed_ok.mp check
  cases record <;> try exact False.elim second
  obtain ⟨_,_,_,invoke⟩ := followed_ok.mp second
  obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp invoke
  exact Except.ok.inj eq

/-- Exactly the completed subscriptions, in iteration order. The
terminal error (if any) has not yet been handled here. -/
inductive Prefix (δ : Dispatch) (r : Realm) (it : IteratorRecord) (visit : Visitor σ) :
    Heap → σ → List Value → Heap → σ → Prop where
  | empty {h : Heap} {s : σ} : Prefix δ r it visit h s [] h s
  | more {h m z f : Heap} {v : Value} {s t : σ} (take : stepValue δ r it h m (.ok (some v)))
      (act : visit s v m z (.ok next)) (rest : Prefix δ r it visit z next vs f t) :
      Prefix δ r it visit h s (v::vs) f t

theorem Prefix.index (sequence : Prefix δ r it (subscribe δ r kind ctor cap resolve results)
    h i items f j) : j = i + items.length := by
  induction sequence with
  | empty => simp
  | more _ ok _ ih => rw [ih,index_next ok,List.length_cons]; omega

def End (δ : Dispatch) (r : Realm) (it : IteratorRecord) (visit : Visitor σ)
    (endStep : Effect Value) (h : Heap) (s : σ) (f : Heap) (reply : Reply) : Prop :=
  (∃ e, stepValue δ r it h f (.error e) ∧ reply = (it.finish,.error e)) ∨
  (∃ m answer, stepValue δ r it h m (.ok none) ∧ endStep m f answer ∧ reply = (it.finish,answer)) ∨
  ∃ m v e, stepValue δ r it h m (.ok (some v)) ∧ visit s v m f (.error e) ∧
    reply = (it,.error e)

theorem trace_iff : Trace δ r it visit endStep h s f reply ↔
    ∃ items m t, Prefix δ r it visit h s items m t ∧ End δ r it visit endStep m t f reply := by
  constructor
  · intro act
    induction act with
    | failed step => exact ⟨[],_,_,.empty,.inl ⟨_,step,rfl⟩⟩
    | done step last => exact ⟨[],_,_,.empty,.inr (.inl ⟨_,_,step,last,rfl⟩)⟩
    | abrupt step bad => exact ⟨[],_,_,.empty,.inr (.inr ⟨_,_,_,step,bad,rfl⟩)⟩
    | more step act _ ih =>
      obtain ⟨xs,_,_,seq,ending⟩ := ih
      exact ⟨_::xs,_,_,.more step act seq,ending⟩
  · rintro ⟨_,_,_,seq,ending⟩
    induction seq with
    | empty =>
      rcases ending with ⟨_,step,rfl⟩|⟨_,_,step,last,rfl⟩|⟨_,_,_,step,bad,rfl⟩
      · exact .failed step
      · exact .done step last
      · exact .abrupt step bad
    | more step act _ ih => exact .more step act (ih ending)

theorem indexed_iff :
    Trace δ r it (subscribe δ r kind ctor cap resolve results) endStep h 0 f reply ↔
    ∃ items m, Prefix δ r it (subscribe δ r kind ctor cap resolve results) h 0 items m items.length ∧
      End δ r it (subscribe δ r kind ctor cap resolve results) endStep m items.length f reply := by
  rw [trace_iff]
  constructor
  · rintro ⟨items,m,j,p,ending⟩
    have eq := p.index
    rw [Nat.zero_add] at eq
    subst j
    exact ⟨_,_,p,ending⟩
  · rintro ⟨_,_,p,e⟩; exact ⟨_,_,_,p,e⟩

/-- With a record just obtained by GetIterator, *only* a failure in
one of the visits leaves [[Done]] false on return. This works equally
for a counted subscription or a race. -/
theorem close_iff (active : it.done = false) :
    Trace δ r it visit endStep h s f reply ∧ reply.1.done = false ↔
    ∃ items m t a v e, Prefix δ r it visit h s items m t ∧
      stepValue δ r it m a (.ok (some v)) ∧ visit t v a f (.error e) ∧ reply = (it,.error e) := by
  rw [trace_iff]
  constructor
  · rintro ⟨⟨_,_,_,p,(⟨_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,act,fail,eq⟩)⟩,no⟩
    · cases no
    · cases no
    · exact ⟨_,_,_,_,_,_,p,act,fail,eq⟩
  · rintro ⟨_,_,_,_,_,_,p,act,fail,rfl⟩
    exact ⟨⟨_,_,_,p,.inr (.inr ⟨_,_,_,act,fail,rfl⟩)⟩,active⟩

theorem success_iff :
    Trace δ r it visit endStep h s f (other,.ok v) ↔
    other = it.finish ∧ ∃ items m t a, Prefix δ r it visit h s items m t ∧
      stepValue δ r it m a (.ok none) ∧ endStep a f (.ok v) := by
  rw [trace_iff]
  constructor
  · rintro ⟨_,_,_,p,(⟨_,_,eq⟩|⟨_,_,take,last,eq⟩|⟨_,_,_,_,_,eq⟩)⟩ <;> cases eq
    exact ⟨rfl,_,_,_,_,p,take,last⟩
  · rintro ⟨rfl,_,_,_,_,p,take,last⟩
    exact ⟨_,_,_,p,.inr (.inl ⟨_,_,take,last,rfl⟩)⟩

theorem counted_answer (act : counted δ r kind it ctor cap resolve h f (.ok (other,.ok v))) :
    other = it.finish ∧ v = .object cap.promise := by
  obtain ⟨_,_,_,eq,trace⟩ := counted_iff.mp act
  cases eq
  obtain ⟨done,_,_,_,_,_,_,last⟩ := success_iff.mp trace
  obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp last
  exact ⟨done,Except.ok.inj eq⟩

theorem perform_answer (act : perform δ r kind it ctor cap resolve h f (.ok (other,.ok v))) :
    other = it.finish ∧ v = .object cap.promise := by
  cases kind with
  | race =>
    obtain ⟨_,eq,trace⟩ := act
    cases eq
    obtain ⟨done,_,_,_,_,_,_,_,last⟩ := success_iff.mp trace
    exact ⟨done,Except.ok.inj last⟩
  | _ => exact counted_answer act

end Ecma262.Runtime.PromiseIteration
