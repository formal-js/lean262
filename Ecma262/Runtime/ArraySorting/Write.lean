module

public import Ecma262.Runtime.ArraySorting.Policy
public import Ecma262.Runtime.StandardConstructors.Entries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords OperatorsAudit
open Ecma262.Runtime.Sort (Mode Prepared)
open ArraySplice (Action steps Prefix act loop yields append steps_ok steps_error)
open ArrayMoves (run_index check_eq set_eq)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {mode : Mode} {st : Prepared} {items : List Value}
  {h z : Heap} {v : Value} {e : Abrupt}

/-- The original object's trailing indices are deleted in ascending
order, after the last Set. The copy receives only data definitions. -/
def writes (st : Prepared) (items : List Value) : Mode → List Action
  | .inPlace =>
    (items.zipIdx.map fun (v,i) => Action.assign st.obj i v) ++
    ((List.range' items.length (st.length-items.length)).map (Action.erase st.obj))
  | .copy => items.zipIdx.map fun (v,i) => Action.insert st.destination i v

def store (δ : Dispatch) (mode : Mode) (st : Prepared) (items : List Value) : Effect Value :=
  followed (steps δ (writes st items mode)) fun _ => success (.object st.destination)

theorem write_eq : run δ (Sort.writeResult mode st items) = store δ mode st items := by
  cases mode <;>
    simp only [Sort.writeResult,store,writes,Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one,beq_iff_eq,
      reduceCtorEq,ite_true,ite_false,Bind.bind,pure,run_bind,run_done,append,followed_assoc]
  · congr 1
    · apply loop
      rintro ⟨v,i⟩
      simp only [yields,act,run_bind,run_index,set_eq,run_done,followed_assoc]
    · funext u
      congr 1
      apply loop
      intro i
      simp only [yields,act,run_bind,run_index,deletePropertyOrThrow,check_eq,run_done,followed_assoc]
  · congr 1
    apply loop
    rintro ⟨v,i⟩
    simp only [yields,act,run_bind,run_index,createDataPropertyOrThrow,createDataProperty,
      check_eq,run_done,followed_assoc]

theorem store_ok :
    store δ mode st items h z (.ok v) ↔
      Prefix δ (writes st items mode) h z ∧ v = .object st.destination := by
  rw [store,followed_ok]
  constructor
  · rintro ⟨_,⟨⟩,all,rfl,eq⟩
    exact ⟨steps_ok.mp all,Except.ok.inj eq⟩
  · rintro ⟨all,rfl⟩
    exact ⟨_,_,steps_ok.mpr all,rfl,rfl⟩

theorem store_error :
    store δ mode st items h z (.error e) ↔
      ∃ before x after mid, writes st items mode = before ++ x :: after ∧
        Prefix δ before h mid ∧ act δ x mid z (.error e) := by
  simp only [store,followed_error,steps_error,success,reduceCtorEq,and_false,exists_false,or_false]

def destination : Action → Nat
  | .assign _ i _ | .insert _ i _ | .erase _ i => i
  | .sparse _ _ _ i | .dense _ _ _ i | .retain _ _ i | .move _ _ i | .length _ i => i

/-- All keys touched in write-back are exactly the indices from zero
through the original length minus one. The source may have mutated. -/
theorem destinations (bound : items.length ≤ st.length)
    (full : mode = .copy → items.length = st.length) :
    (writes st items mode).map destination = List.range' 0 st.length := by
  cases mode with
  | inPlace =>
    rw [writes,List.map_append,List.map_map,List.map_map]
    change (items.zipIdx.map Prod.snd) ++ (List.range' items.length (st.length-items.length)).map id = _
    rw [List.map_id,List.zipIdx_map_snd]
    simpa only [Nat.zero_add,Nat.add_sub_of_le bound] using
      List.range'_append_1 (s := 0) (m := items.length) (n := st.length-items.length)
  | copy =>
    rw [writes,List.map_map]
    change items.zipIdx.map Prod.snd = _
    rw [List.zipIdx_map_snd,full rfl]

private theorem as_fill :
    Sort.writeResult .copy st items =
      Program.bind (StandardConstructors.Array.fill st.destination 0 items)
        (fun o => .done (.object o)) := by
  simp only [Sort.writeResult,StandardConstructors.Array.fill,Bind.bind,pure,
    Program.bind_assoc,Ecma262.Runtime.Program.done_bind,beq_iff_eq,reduceCtorEq,ite_false]

/-- The draft marks toSorted's writes with !. For the fresh array still
unpublished after reads and comparisons, the entire write-back is a
determinate normal completion and defines every index. -/
theorem dense (arrays : TemplateAudit.Arrays δ)
    (live : h.objects st.destination = some (ArrayInstances.initial r st.length))
    (room : st.length < 2^32) (full : items.length = st.length) :
    ∃ z c, TemplateAudit.Exact δ h (Sort.writeResult .copy st items) z (.object st.destination) ∧
      z.objects st.destination = some c ∧
      StandardConstructors.Array.Contents r.arrayProto st.length items c := by
  have init := StandardConstructors.Array.fresh r r.arrayProto room
  obtain ⟨z,c,fill,here,state⟩ :=
    StandardConstructors.Array.filled arrays live init items (by simp [full])
  rw [as_fill]
  exact ⟨z,c,fill.bind (.done _ _ _),here,state⟩

end Ecma262.Runtime.ArraySorting
