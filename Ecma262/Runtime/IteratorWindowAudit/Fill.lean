module

public import Ecma262.Runtime.IteratorWindowAudit.Batch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
open LazyFn (Yield)
open ObjectGrouping (Drain collect)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

/-- One unfolding of a relational repeat. Only finite runs have such
evidence, so this also works for unbounded drop and infinite sources. -/
theorem unfold_collect (op : σ → Effect (σ ⊕ α)) (x : σ) :
    collect op x = followed (op x) fun
      | .inl next => collect op next
      | .inr result => success result := by
  funext h final out
  apply propext
  constructor
  · intro ran
    cases ran with
    | done last => exact .inl ⟨_,_,last,rfl,rfl⟩
    | failed err => exact .inr ⟨_,err,rfl⟩
    | advance step rest => exact .inl ⟨_,_,step,rest⟩
  · rintro (⟨_,next|result,step,rest⟩ | ⟨_,err,rfl⟩)
    · exact .advance step rest
    · obtain ⟨rfl,rfl⟩ := rest
      exact .done step
    · exact .failed err

def batch (δ : Dispatch) (r : Realm) (it : IteratorRecord) (k : Kind)
    (n : Nat) (xs : List Value) := collect (turn δ r it k n) (k.encode xs)

def output (r : Realm) (xs : List Value) (state : LazyState) : Effect Yield :=
  followed (ObjectLists.array r xs) fun id => success (some (.object id,state))

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {k : Kind}
  {h z : Heap} {n : Nat} {xs : List Value} {out : Outcome Yield}

theorem final_resume (k : Kind) (it : IteratorRecord) (n : Nat) (xs : List Value) :
    (k.resume it n xs).openIterators = [it] := by cases k <;> rfl

theorem unfold_batch (bound : k = .chunks → xs.length < n) :
    batch δ r it k n xs = followed (stepValue δ r it) fun
      | none =>
        if k.keepShort && !xs.isEmpty && xs.length < n then output r xs .lastPartial
        else success none
      | some v =>
        let next := k.add n xs v
        if next.length = n then output r next (k.resume it n next)
        else batch δ r it k n next := by
  unfold batch
  rw [unfold_collect,turn,Kind.inverse,followed_assoc]
  congr 1; funext val
  cases val with
  | none =>
    cases k with
    | chunks =>
      cases empty : xs.isEmpty <;>
        simp [finalStep,Kind.keepShort,empty,bound rfl,emit,output,followed_assoc,followed_success]
    | windows allow =>
      simp only [finalStep,Kind.keepShort]
      split <;> simp only [*,Bool.false_eq_true,ite_true,ite_false,emit,output,followed_assoc,followed_success]
  | some v =>
    dsimp only
    split <;> simp only [emit,output,followed_assoc,followed_success]

/-- Read only the requested prefix. In particular an exact-size chunk
does not issue the next call which would detect exhaustion. -/
inductive Reads (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Heap → List Value → Heap → Prop
  | nil {h : Heap} : Reads δ r it h [] h
  | cons {h m z : Heap} {v : Value} {vs : List Value}
      (first : stepValue δ r it h m (.ok (some v))) (rest : Reads δ r it m vs z) :
      Reads δ r it h (v::vs) z

def short (r : Realm) (k : Kind) (vs : List Value) :=
  if k.keepShort && !vs.isEmpty then output r vs .lastPartial else success none

/-- A full buffer is yielded immediately. A short buffer requires a final
done or abrupt pull. Only the done case can produce a partial result. -/
def EndAt (δ : Dispatch) (r : Realm) (it : IteratorRecord) (k : Kind)
    (n : Nat) (vs : List Value) : Effect Yield := fun h z out =>
  (vs.length = n ∧ output r vs (k.resume it n vs) h z out) ∨
    (vs.length < n ∧ ((∃ m, stepValue δ r it h m (.ok none) ∧ short r k vs m z out) ∨
      ∃ err, stepValue δ r it h z (.error err) ∧ out = .error err))

private theorem extend {v : Value} (small : xs.length < n) :
    k.add n xs v = xs ++ [v] := by
  cases k <;> simp [Kind.add,Nat.ne_of_lt small]

private theorem before_full (small : xs.length < n) :
    batch δ r it k n xs = followed (stepValue δ r it) fun
    | none => short r k xs
    | some v =>
      let next := xs ++ [v]
      if next.length = n then output r next (k.resume it n next)
      else batch δ r it k n next := by
  rw [unfold_batch (fun _ => small)]
  congr 1; funext got
  cases got <;> simp [short,small,extend small]

theorem fill (small : xs.length < n) :
    batch δ r it k n xs h z out ↔
      ∃ vs m, Reads δ r it h vs m ∧ EndAt δ r it k n (xs ++ vs) m z out := by
  suffices all : ∀ fuel : Nat, xs.length + fuel = n →
    (batch δ r it k n xs h z out ↔
      ∃ vs m, Reads δ r it h vs m ∧ EndAt δ r it k n (xs ++ vs) m z out) by
    exact all (n-xs.length) (by omega)
  intro fuel
  induction fuel generalizing h xs with
  | zero => intro; omega
  | succ fuel ih =>
    intro room
    rw [before_full small]
    constructor
    · rintro (⟨m,_|v,first,tail⟩|⟨err,fail,rfl⟩)
      · refine ⟨[],h,.nil,?_⟩
        rw [List.append_nil]
        exact .inr ⟨small,.inl ⟨_,first,tail⟩⟩
      · dsimp only at tail
        split at tail
        · exact ⟨[v],m,.cons first .nil,.inl ⟨by assumption,tail⟩⟩
        have size : (xs ++ [v]).length = xs.length+1 := by simp
        obtain ⟨ys,f,read,last⟩ := (ih (xs := xs ++ [v]) (by omega) (by omega)).mp tail
        rw [List.append_assoc,List.singleton_append] at last
        exact ⟨_,_,.cons first read,last⟩
      · refine ⟨[],h,.nil,?_⟩
        rw [List.append_nil]
        exact .inr ⟨small,.inr ⟨err,fail,rfl⟩⟩
    · rintro ⟨vs,m,read,last⟩
      cases read with
      | nil =>
        rw [List.append_nil] at last
        rcases last with ⟨eq,_⟩|⟨_,⟨_,done,short⟩|fail⟩
        · omega
        · exact .inl ⟨_,_,done,short⟩
        · exact .inr fail
      | @cons _ b _ v ys first rest =>
        refine .inl ⟨b,_,first,?_⟩
        dsimp only
        rw [←List.singleton_append,←List.append_assoc] at last
        have size : (xs ++ [v]).length = xs.length+1 := by simp
        split
        · have nil : ys = [] := by
            have le : ((xs ++ [v]) ++ ys).length ≤ n := by
              rcases last with ⟨eq,_⟩|⟨lt,_⟩ <;> omega
            rw [List.length_append] at le
            exact List.length_eq_zero_iff.mp (by omega)
          subst ys
          cases rest
          rw [List.append_nil] at last
          exact last.resolve_right (fun bad => by have := bad.1; omega) |>.2
        · exact (ih (by omega) (by omega)).mpr ⟨_,_,rest,last⟩

end Ecma262.Runtime.IteratorWindowAudit
