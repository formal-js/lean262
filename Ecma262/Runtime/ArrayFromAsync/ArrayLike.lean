module

public import Ecma262.Runtime.ArrayFromAsync.Mapping

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open ReferenceRecords
open SimpleAudit (before)
open Interfaces (prepareAwait await_then)
open RegExpReplaceAudit (readKey)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {δ : Dispatch} {dest input : ObjectId} {h m z f : Heap}
  {ctor items mapper recv v pending reason : Value} {k i n : Nat} {prop : Key} {rest : List Nat}

theorem snapshot (prepared : setup δ r ctor items mapper h f (.ok (.arrayLike dest input n))) :
    n < 2^53 ∧ (List.range n).Nodup ∧
      ∀ k ∈ List.range n, k < n ∧ Index.At (Number.ofInt k) k := by
  obtain ⟨_,_,_,proceed⟩ := followed_ok.mp prepared
  obtain ⟨_,_|it,_,branch⟩ := followed_ok.mp proceed
  · obtain ⟨_,⟨o,len⟩,got,tail⟩ := followed_ok.mp branch
    obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp tail
    cases eq
    have small := ArrayPublic.bound got
    exact ⟨small,List.nodup_range,fun k mem => ⟨List.mem_range.mp mem,
      Index.at_ofInt k (Nat.lt_trans (List.mem_range.mp mem) small)⟩⟩
  · obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp branch
    cases eq

def afterGet (r : Realm) (dest input : ObjectId) (mapper recv : Value) (n k : Nat)
    (prop : Key) (rest : List Nat) (ans : Outcome Value) : Program Value :=
  Program.bind (.endWith ans) fun v =>
  Program.bind (writeValue r dest mapper recv k prop v) fun _ =>
    copies r dest input mapper recv n rest

def afterCopyMap (r : Realm) (dest input : ObjectId) (mapper recv : Value) (n : Nat)
    (prop : Key) (rest : List Nat) (ans : Outcome Value) : Program Value :=
  Program.bind (defineAfter dest prop ans) fun _ => copies r dest input mapper recv n rest

/-- Get visits even a hole. Its result, unlike an async iterator's value
property, is always awaited before passing it to the mapper or writing it. -/
theorem get_await (safe : k < 2^53) (spell : Index.Spelling prop k)
    (get : readKey δ input prop h m (.ok pending))
    (ready : Runs δ m (prepareAwait r pending) f (.ok i)) :
    Suspends δ h (copies r dest input mapper recv n (k :: rest)) f (.awaitAt i)
      (afterGet r dest input mapper recv n k prop rest) := by
  unfold readKey at get
  rw [←run_invoke] at get
  rw [copies]
  simp only [copy,Bind.bind,Program.bind_assoc]
  apply before (format safe spell r)
  apply before get
  exact await_then ready _

theorem rejected_get :
    afterGet r dest input mapper recv n k prop rest (.error (.thrown reason)) =
      .fail (.thrown reason) := rfl

theorem array_maps (enabled : mapper ≠ .undefined)
    (called : dispatchCall δ mapper recv [v,.number (Number.ofInt k)] h z (.ok pending))
    (ready : Runs δ z (prepareAwait r pending) f (.ok i)) :
    Suspends δ h (afterGet r dest input mapper recv n k prop rest (.ok v)) f (.awaitAt i)
      (afterCopyMap r dest input mapper recv n prop rest) :=
  SimpleAudit.extend_suspension (map_wait enabled called ready) _

theorem rejected_copy_map :
    afterCopyMap r dest input mapper recv n prop rest (.error (.thrown reason)) =
      .fail (.thrown reason) := rfl

theorem mapped_copy :
    afterCopyMap r dest input mapper recv n prop rest (.ok v) =
      Program.bind (createDataPropertyOrThrow dest prop v)
        (fun _ => copies r dest input mapper recv n rest) := rfl

theorem direct_copy :
    afterGet r dest input .undefined recv n k prop rest (.ok v) =
      Program.bind (createDataPropertyOrThrow dest prop v)
        (fun _ => copies r dest input .undefined recv n rest) := rfl

theorem copy_then :
    Runs δ h (afterCopyMap r dest input mapper recv n prop rest (.ok v)) f out ↔
      (∃ z, ArrayFrom.define δ dest prop v h z (.ok ()) ∧
        Runs δ z (copies r dest input mapper recv n rest) f out) ∨
      (∃ err, ArrayFrom.define δ dest prop v h f (.error err) ∧ out = .error err) := by
  rw [mapped_copy,Conventions.question_iff,←ArrayFrom.run_define]
  apply or_congr_left
  exact ⟨fun ⟨m,_,ok,rest⟩ => ⟨m,ok,rest⟩,fun ⟨m,ok,rest⟩ => ⟨m,(),ok,rest⟩⟩

theorem empty :
    run δ (copies r dest input mapper recv n []) = ArrayFrom.finish δ dest n :=
  ArrayFrom.run_finish

/-- A nonempty array-like input cannot complete normally before the
first suspension. Only Get or Await preparation can exit at this stage. -/
theorem copies_now (safe : k < 2^53) :
    Runs δ h (copies r dest input mapper recv n (k :: rest)) f out ↔
    ∃ prop e, Index.Spelling prop k ∧ out = .error e ∧
      (readKey δ input prop h f (.error e) ∨
        ∃ m pending, readKey δ input prop h m (.ok pending) ∧
          Runs δ m (prepareAwait r pending) f (.error e)) := by
  rw [copies]
  simp only [copy,Bind.bind,Program.bind_assoc]
  rw [Conventions.question_iff]
  have eq (z : Heap) (ans : Outcome Key) : Runs δ h (indexKey k) z ans ↔
      z = h ∧ ∃ prop, ans = .ok prop ∧ Index.Spelling prop k := by
    change run δ _ _ _ _ ↔ _
    rw [RegExpReplaceAudit.run_decimal safe r.options.roundUp]; rfl
  simp only [eq]
  constructor
  · rintro (⟨_,_,⟨rfl,_,eq,spell⟩,go⟩|⟨_,⟨_,_,bad,_⟩,_⟩)
    · cases eq
      change Runs _ _ _ _ _ at go
      rcases Conventions.question_iff.mp go with ⟨_,_,get,more⟩|⟨_,get,eq⟩
      · rcases Conventions.question_iff.mp more with ⟨_,_,bad,_⟩|⟨_,bad,eq⟩
        · exact (no_normal_await _ bad).elim
        obtain ⟨_,prep,err⟩ := SimpleAudit.await_run.mp bad
        cases err
        refine ⟨_,_,spell,eq,.inr ⟨_,_,?_,prep⟩⟩
        rw [readKey,←run_invoke]; exact get
      · refine ⟨_,_,spell,eq,.inl ?_⟩
        rw [readKey,←run_invoke]; exact get
    · contradiction
  · rintro ⟨key,e,spell,rfl,fail⟩
    refine .inl ⟨h,key,⟨rfl,_,rfl,spell⟩,?_⟩
    rcases fail with get|⟨_,_,get,prep⟩
    · rw [readKey,←run_invoke] at get
      exact Runs.bind_abrupt get
    rw [readKey,←run_invoke] at get
    exact Runs.bind_normal get (Runs.bind_abrupt (SimpleAudit.await_run.mpr ⟨_,prep,rfl⟩))

end Ecma262.Runtime.ArrayFromAsync
