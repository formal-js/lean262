module

public import Ecma262.Runtime.IteratorWindowAudit.Drop

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit

open ReferenceRecords ArgumentAudit
open LazyFn (Yield)
open StandardConstructors.Array (Contents fresh)
open DestructuringAudit.Fresh (array_index lengthAfter newLength)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {k : Kind} {o : ObjectId}
  {h z : Heap} {n : Nat} {allow : Bool} {xs : List Value} {out : Outcome Yield}
  {state : LazyState} {v : Value} {ys : List Value} {c : Cell}

/-- The produced object has exactly the requested entries. No array
length overflow occurs even at the largest valid chunk size. -/
theorem dense (live : h.objects o = some c) (current : Contents r.arrayProto xs.length xs c)
    (placed : ObjectLists.Placed o h c xs.length ys z)
    (small : xs.length + ys.length < 2^32) :
    ∃ b, z.objects o = some b ∧ Contents r.arrayProto (xs ++ ys).length (xs ++ ys) b ∧
      ∀ j, j ≠ o → z.objects j = h.objects j := by
  induction ys generalizing h c xs with
  | nil =>
    rw [ObjectLists.Placed] at placed
    subst z
    rw [List.append_nil]
    exact ⟨c,live,current,fun _ _ => rfl⟩
  | cons y ys ih =>
    rw [List.length_cons] at small
    have lt : xs.length < 2^32-1 := by omega
    rw [ObjectLists.Placed] at placed
    obtain ⟨s,fmt,rest⟩ := placed
    have step := current.add y ((array_index fmt).mpr ⟨rfl,lt⟩) fmt
    rw [newLength,ite_eq_left lt,Nat.max_eq_right (by omega),
      ←show (xs ++ [y]).length = xs.length+1 by simp] at step
    dsimp only at rest
    rw [lengthAfter,Nat.min_eq_left (by omega),←show (xs ++ [y]).length = xs.length+1 by simp] at rest
    obtain ⟨b,found,correct,others⟩ := ih (Heap.get_set ..) step rest (by simp; omega)
    rw [List.append_assoc,List.singleton_append] at correct
    exact ⟨_,found,correct,fun j ne => (others j ne).trans (Heap.get_other _ _ _ _ ne)⟩

theorem yield_array (ok : output r xs state h z out) (small : xs.length < 2^32) :
    ∃ o b, h.objects o = none ∧ out = .ok (some (.object o,state)) ∧ z.objects o = some b ∧
      Contents r.arrayProto xs.length xs b ∧ ∀ j, j ≠ o → z.objects j = h.objects j := by
  rcases ok with ⟨_,_,⟨o,free,eq,placed⟩,rfl,reply⟩|⟨_,⟨_,_,eq,_⟩,_⟩ <;> cases eq
  obtain ⟨b,found,data,others⟩ := dense (Heap.get_set ..) (fresh r r.arrayProto (by decide))
    placed (by simpa using small)
  exact ⟨_,b,free,reply,found,data,fun j ne => (others j ne).trans (Heap.get_other _ _ _ _ ne)⟩

/-- The initial window and every fresh chunk have the same request
discipline, except for the undersized result policy and saved state. -/
theorem initial (arrays : TemplateAudit.Arrays δ) (pos : 0 < n) :
    Runs δ h (lazyStep r (k.resume it n [])) z out ↔
      ∃ vs m, Reads δ r it h vs m ∧ EndAt δ r it k n vs m z out := by
  have start : run δ (lazyStep r (k.resume it n [])) = batch δ r it k n [] := by
    cases k
    · exact run_chunks arrays
    · exact run_windows arrays _
  change run δ _ _ _ _ ↔ _
  rw [start,fill pos]
  simp only [List.nil_append]

/-- Resumption with a full buffer takes exactly one step. Even if
allow-partial is requested, exhaustion never yields a shrinking suffix. -/
theorem slide (arrays : TemplateAudit.Arrays δ) (pos : 0 < n) (full : xs.length = n) :
    run δ (lazyStep r (.windows it n allow xs)) =
      followed (stepValue δ r it) fun
        | none => success none
        | some x => output r (xs.tail ++ [x]) (.windows it n allow (xs.tail ++ [x])) := by
  rw [run_windows arrays]
  change batch δ r it (.windows allow) n xs = _
  rw [unfold_batch (by intro; contradiction)]
  congr 1; funext reply
  cases reply with
  | none => simp [full]
  | some x =>
    have size : (xs.tail ++ [x]).length = n := by rw [List.length_append,List.length_tail]; simp; omega
    simp only [Kind.add,Kind.resume,ite_eq_left full,size,ite_true]

theorem settled : run δ (lazyStep r .lastPartial) = success none ∧
    LazyState.lastPartial.openIterators = [] := ⟨run_done _,rfl⟩

end Ecma262.Runtime.IteratorWindowAudit
