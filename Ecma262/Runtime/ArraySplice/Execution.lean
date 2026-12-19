module

public import Ecma262.Runtime.ArraySplice.Schedule

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords OperatorsAudit ArrayMoves
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {δ : Dispatch} {r : Realm} {recv : Value} {args items : List Value}
  {o a : ObjectId} {n start del : Nat} {h z : Heap} {e : Abrupt}

inductive Form
  | splice
  | toSpliced

def result (δ : Dispatch) (r : Realm) (o : ObjectId) (n del ins : Nat) : Form → Effect ObjectId
  | .splice => ArrayPublic.species δ r o del
  | .toSpliced => ArrayPublic.Species.ordinary r (n+ins-del)

def schedule (o a : ObjectId) (n start del : Nat) (items : List Value) :
    Form → List Action
  | .splice => mutation o a n start del items
  | .toSpliced => copying o a n start del items

/-- The length guard precedes any allocation, species operation or
property access on the result. All reads and moves follow allocation. -/
def edit (δ : Dispatch) (r : Realm) (form : Form) (o : ObjectId)
    (n start del : Nat) (items : List Value) : Effect Value :=
  if n + items.length - del > 2^53 - 1 then failure .typeError else
    followed (result δ r o n del items.length form) fun a =>
    followed (steps δ (schedule o a n start del items form)) fun _ =>
      success (.object a)

def operation (δ : Dispatch) (r : Realm) (form : Form) (recv : Value)
    (args : List Value) : Effect Value :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
  followed (counts δ r n args) fun (start,del) =>
    edit δ r form o n start del (args.drop 2)

private def changeInPlace (o a : ObjectId) (n start del : Nat)
    (items : List Value) : Program Value := do
  ArrayFn.copySparse o a start 0 del
  ArrayFn.setLength a del
  relocate o n start del items.length
  ArrayFn.writeItems o start items
  ArrayFn.setLength o (n+items.length-del)
  return .object a

private theorem original :
    ArrayFn.splice r recv args = (do
      let (o,n) ← ArrayFn.receiver r recv
      let (start,del) ← ArrayFn.spliceCounts r n args
      let items := args.drop 2
      if n + items.length - del > 2^53-1 then return ← .raise .typeError
      let a ← arraySpeciesCreate r o del
      changeInPlace o a n start del items) := by
  simp only [ArrayFn.splice,Bind.bind]
  congr 1
  funext pair
  obtain ⟨o,n⟩ := pair
  congr 1
  funext pair
  obtain ⟨start,del⟩ := pair
  split
  · rfl
  congr 1
  funext a
  by_cases less : (args.drop 2).length < del <;>
    by_cases more : (args.drop 2).length > del <;>
      simp only [changeInPlace,relocate,Bind.bind,pure,less,more,ite_true,ite_false,
        Program.bind_assoc,Ecma262.Runtime.Program.done_bind]

private theorem change_eq :
    run δ (changeInPlace o a n start del items) =
      followed (steps δ (mutation o a n start del items)) (fun _ => success (.object a)) := by
  simp only [changeInPlace,mutation,append,steps,Bind.bind,pure,run_bind,sparse_eq,
    ArrayFn.setLength,set_eq,relocate_eq,place_eq,run_done,followed_assoc,followed_success,
    act,ArrayFn.number]

theorem splice_eq : run δ (ArrayFn.splice r recv args) = operation δ r .splice recv args := by
  simp only [original,operation,edit,Bind.bind,run_bind,ArrayPublic.run_receiver,run_counts,
    run_if,run_raise,ArrayPublic.run_species,change_eq,result,schedule]

private theorem copied :
    ArrayFn.toSpliced r recv args = (do
      let (o,n) ← ArrayFn.receiver r recv
      let (start,del) ← ArrayFn.spliceCounts r n args
      let items := args.drop 2
      if n + items.length - del > 2^53-1 then return ← .raise .typeError
      let a ← arrayCreate r (n + items.length - del)
      reproduce o a n start del items
      return .object a) := by
  simp only [ArrayFn.toSpliced,reproduce,Bind.bind,pure,Program.bind_assoc,Ecma262.Runtime.Program.done_bind]

theorem toSpliced_eq :
    run δ (ArrayFn.toSpliced r recv args) = operation δ r .toSpliced recv args := by
  simp only [copied,operation,edit,Bind.bind,pure,run_bind,ArrayPublic.run_receiver,run_counts,
    run_if,run_raise,ArrayPublic.Species.run_ordinary,reproduce_eq,
    result,schedule,run_done]

variable {form : Form} {v : Value}

/-- A completed call has one length snapshot and count selection, a
successful guard, a selected result, and the complete effectful schedule. -/
theorem normal :
    operation δ r form recv args h z (.ok v) ↔
    ∃ o n start del a m c t,
      ArrayPublic.receiver δ r recv h m (.ok (o,n)) ∧
      counts δ r n args m c (.ok (start,del)) ∧
      n + (args.drop 2).length - del < 2^53 ∧
      result δ r o n del (args.drop 2).length form c t (.ok a) ∧
      Prefix δ (schedule o a n start del (args.drop 2) form) t z ∧
      v = .object a := by
  simp only [operation,followed_ok]
  constructor
  · rintro ⟨m,⟨o,n⟩,receiver,c,⟨start,del⟩,chosen,rest⟩
    unfold edit at rest
    split at rest
    · cases rest.2
    simp only [followed_ok,success,Except.ok.injEq] at rest
    obtain ⟨t,a,created,_,⟨⟩,run,rfl,rfl⟩ := rest
    exact ⟨o,n,start,del,a,m,c,t,receiver,chosen,by omega,created,steps_ok.mp run,rfl⟩
  · rintro ⟨o,n,start,del,a,m,c,t,receiver,chosen,small,created,run,rfl⟩
    refine ⟨m,(o,n),receiver,c,(start,del),chosen,?_⟩
    dsimp only [edit]
    split
    · omega
    simp only [followed_ok]
    exact ⟨_,_,created,_,_,steps_ok.mpr run,rfl,rfl⟩

/-- Abrupt completions include receiver conversion and count conversion,
the safe-integer guard, species or allocation, and the first failing
scheduled action. Every stage retains the heap at which it failed. -/
theorem abrupt :
    operation δ r form recv args h z (.error e) ↔
    ArrayPublic.receiver δ r recv h z (.error e) ∨
    ∃ m o n, ArrayPublic.receiver δ r recv h m (.ok (o,n)) ∧
      (counts δ r n args m z (.error e) ∨
      ∃ c start del, counts δ r n args m c (.ok (start,del)) ∧
        if n + (args.drop 2).length - del > 2^53 - 1 then z = c ∧ e = .fault .typeError
        else result δ r o n del (args.drop 2).length form c z (.error e) ∨
          ∃ t a, result δ r o n del (args.drop 2).length form c t (.ok a) ∧
            ∃ before x after last,
              schedule o a n start del (args.drop 2) form = before ++ x :: after ∧
              Prefix δ before t last ∧ act δ x last z (.error e)) := by
  simp only [operation,followed_error,Prod.exists]
  apply or_congr_right
  refine exists_congr fun m => exists_congr fun o => exists_congr fun n => ?_
  refine and_congr_right fun _ => or_congr_right ?_
  refine exists_congr fun c => exists_congr fun start => exists_congr fun del => ?_
  refine and_congr_right fun _ => ?_
  unfold edit
  split
  · simp [ReferenceRecords.failure]
  · simp only [followed_error,steps_error,success,reduceCtorEq,and_false,exists_false,or_false]

end Ecma262.Runtime.ArraySplice
