module

public import Ecma262.Runtime.ArrayFolds.Reduce

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ReferenceRecords
open ArrayFn (number)
open RegExpReplaceAudit (decimalKey readKey)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {o : ObjectId} {cb v : Value} {i : Nat}
  {h m f : Heap} {xs seen called : List Nat} {acc next vis : Option Value}

/-- Every present value (including undefined) results from an actual Get.
A failed presence test has no such read, and a successful false one
continues with the heap returned by HasProperty. -/
theorem probe_ok :
    probe δ o i h f (.ok vis) ↔
      ∃ k, Index.Spelling k i ∧
        ((method δ o (.has k) h f (.ok false) ∧ vis = none) ∨
          ∃ mid v, method δ o (.has k) h mid (.ok true) ∧
            readKey δ o k mid f (.ok v) ∧ vis = some v) := by
  rw [probe,followed_ok]
  constructor
  · rintro ⟨_,k,⟨rfl,_,eq,spell⟩,rest⟩
    cases eq
    obtain ⟨mid,b,has,more⟩ := followed_ok.mp rest
    refine ⟨_,spell,?_⟩
    cases b
    · obtain ⟨rfl,eq⟩ := more
      exact .inl ⟨has,Except.ok.inj eq⟩
    · obtain ⟨_,v,get,rfl,eq⟩ := followed_ok.mp more
      exact .inr ⟨_,_,has,get,Except.ok.inj eq⟩
  · rintro ⟨k,spell,rest⟩
    refine ⟨h,k,⟨rfl,k,rfl,spell⟩,followed_ok.mpr ?_⟩
    rcases rest with ⟨has,rfl⟩|⟨mid,v,has,get,rfl⟩
    · exact ⟨_,false,has,rfl,rfl⟩
    · exact ⟨_,true,has,followed_ok.mpr ⟨_,_,get,rfl,rfl⟩⟩

theorem step_error :
    step δ o cb i acc h f (.error err) ↔
      ∃ k, Index.Spelling k i ∧
        (method δ o (.has k) h f (.error err) ∨
          ∃ mid, method δ o (.has k) h mid (.ok true) ∧
          (readKey δ o k mid f (.error err) ∨
            ∃ z v a, readKey δ o k mid z (.ok v) ∧ acc = some a ∧
              dispatchCall δ cb .undefined [a,v,number i,.object o] z f (.error err))) := by
  rw [step,followed_error]
  constructor
  · rintro (fail|⟨m,w,got,bad⟩)
    · rw [probe,followed_error] at fail
      rcases fail with ⟨_,_,impossible,_⟩|⟨_,_,⟨rfl,_,eq,spell⟩,rest⟩
      · contradiction
      cases eq
      refine ⟨_,spell,?_⟩
      rcases followed_error.mp rest with has|⟨z,b,has,more⟩
      · exact .inl has
      cases b
      · cases more.2
      rcases followed_error.mp more with read|⟨_,_,_,_,eq⟩
      · exact .inr ⟨_,has,.inl read⟩
      · contradiction
    · obtain ⟨_,spell,read⟩ := probe_ok.mp got
      rcases read with ⟨_,rfl⟩|⟨_,_,has,get,rfl⟩
      · cases bad.2
      cases acc
      · cases bad.2
      rcases followed_error.mp bad with call|⟨_,_,_,_,eq⟩
      · exact ⟨_,spell,.inr ⟨_,has,.inr ⟨_,_,_,get,rfl,call⟩⟩⟩
      · contradiction
  · rintro ⟨k,spell,fail⟩
    rcases fail with has|⟨mid,has,get|⟨z,v,a,get,rfl,call⟩⟩
    · exact .inl (followed_error.mpr (.inr ⟨h,k,⟨rfl,k,rfl,spell⟩,followed_error.mpr (.inl has)⟩))
    · exact .inl (followed_error.mpr (.inr ⟨h,k,⟨rfl,k,rfl,spell⟩,followed_error.mpr
        (.inr ⟨_,true,has,followed_error.mpr (.inl get)⟩)⟩))
    · exact .inr ⟨_,some v,probe_ok.mpr ⟨_,spell,.inr ⟨_,_,has,get,rfl⟩⟩,
        followed_error.mpr (.inl call)⟩

/-- The last two indices of this relation are the list of successful
property reads and the list of callbacks, in their actual order. -/
inductive History (δ : Dispatch) (o : ObjectId) (cb : Value) :
    List Nat → Option Value → Heap → Option Value → Heap → List Nat → List Nat → Prop
  | nil {h : Heap} {a : Option Value} : History δ o cb [] a h a h [] []
  | cons {i : Nat} {xs seen called : List Nat} {h m z f : Heap} {a w b c : Option Value}
      (read : probe δ o i h m (.ok w))
      (add : advance δ o cb i a w m z (.ok b))
      (tail : History δ o cb xs b z c f seen called) :
      History δ o cb (i :: xs) a h c f
        (if w.isSome then i :: seen else seen)
        (if w.isSome && a.isSome then i :: called else called)

private theorem accumulated (ok : advance δ o cb i acc vis h f (.ok next)) :
    next.isSome = (vis.isSome || acc.isSome) := by
  cases vis
  · cases ok.2; rfl
  · cases acc
    · cases ok.2; rfl
    · obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp ok
      cases eq; rfl

theorem History.order (log : History δ o cb xs acc h next f seen called) :
    seen.Sublist xs ∧
    called = (if acc.isSome then seen else seen.drop 1) ∧
    (next = none ↔ acc = none ∧ seen = []) := by
  induction log with
  | nil => simp
  | @cons i xs seen called h m z f a w b c read add tail ih =>
    obtain ⟨sub,eq,empty⟩ := ih
    have fresh := accumulated add
    rw [fresh] at eq
    have absent : b = none ↔ w = none ∧ a = none := by
      cases w <;> cases a <;> cases b <;> simp at fresh ⊢
    rw [absent] at empty
    refine ⟨?_,?_,?_⟩
    · split
      · exact sub.cons_cons i
      · exact sub.cons i
    · cases w <;> cases a <;> simp at eq empty ⊢ <;> simp [eq]
    · cases w <;> cases a <;> simp at eq empty ⊢ <;> simp [empty]

theorem History.continue {rest : List Nat}
    (log : History δ o cb xs acc h next m seen called)
    (ran : reduce δ o cb rest next m f out) :
    reduce δ o cb (xs ++ rest) acc h f out := by
  induction log with
  | nil => exact ran
  | cons read add _ ih =>
    rw [List.cons_append,reduce]
    exact .inl ⟨_,_,followed_ok.mpr ⟨_,_,read,add⟩,ih ran⟩

theorem reduce_ok :
    reduce δ o cb xs acc h f (.ok v) ↔
      ∃ seen called, History δ o cb xs acc h (some v) f seen called := by
  constructor
  · induction xs generalizing h acc with
    | nil =>
      cases acc
      · rintro ⟨_,eq⟩; contradiction
      · rintro ⟨rfl,eq⟩; cases eq; exact ⟨_,_,.nil⟩
    | cons i xs ih =>
      rw [reduce,followed_ok]
      rintro ⟨mid,a,one,rest⟩
      obtain ⟨_,_,read,add⟩ := followed_ok.mp one
      obtain ⟨_,_,tail⟩ := ih rest
      exact ⟨_,_,.cons read add tail⟩
  · rintro ⟨_,_,log⟩
    rw [←List.append_nil xs]
    exact log.continue ⟨rfl,rfl⟩

theorem reduce_error :
    reduce δ o cb xs acc h f (.error err) ↔
    (acc = none ∧ err = .fault .typeError ∧ History δ o cb xs none h none f [] []) ∨
    (∃ pre i post m a seen called, xs = pre ++ i :: post ∧
      History δ o cb pre acc h a m seen called ∧ step δ o cb i a m f (.error err)) := by
  constructor
  · induction xs generalizing h acc with
    | nil =>
      cases acc
      · rintro ⟨rfl,eq⟩
        exact .inl ⟨rfl,Except.error.inj eq,.nil⟩
      · rintro ⟨_,eq⟩; contradiction
    | cons i xs ih =>
      rw [reduce,followed_error]
      rintro (fail|⟨mid,a,one,rest⟩)
      · exact .inr ⟨[],i,xs,_,_,_,_,rfl,.nil,fail⟩
      obtain ⟨_,_,read,add⟩ := followed_ok.mp one
      rcases ih rest with ⟨rfl,rfl,tail⟩|⟨pre,j,post,z,b,_,_,rfl,log,fail⟩
      · have all := History.cons read add tail
        obtain ⟨_,calls,empty⟩ := all.order
        obtain ⟨rfl,noneSeen⟩ := empty.mp rfl
        rw [noneSeen] at all calls
        rw [calls] at all
        exact .inl ⟨rfl,rfl,all⟩
      · exact .inr ⟨i::pre,j,post,z,b,_,_,rfl,.cons read add log,fail⟩
  · rintro (⟨rfl,rfl,log⟩|⟨_,_,_,_,_,_,_,rfl,log,fail⟩)
    · rw [←List.append_nil xs]
      exact log.continue ⟨rfl,rfl⟩
    · apply log.continue
      rw [reduce,followed_error]
      exact .inl fail

end Ecma262.Runtime.ArrayFolds
