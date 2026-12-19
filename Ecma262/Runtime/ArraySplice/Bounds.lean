module

public import Ecma262.Runtime.ArraySplice.Execution

@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords ArrayMoves
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {recv : Value} {args items : List Value}
  {o a : ObjectId} {n start del ins i j k : Nat} {h m c : Heap}
  {x : Action} {form : Form}

/-- The draft's ascending and descending k loops, stated without
the implementation's offset variables. -/
def movement (o : ObjectId) (n start del ins : Nat) : List Action :=
  if ins < del then
    ((List.range' start (n-del-start)).map fun k => Action.move o (k+del) (k+ins)) ++
    (List.range' (n-del+ins) (del-ins)).reverse.map (Action.erase o)
  else if ins > del then
    (List.range' (start+1) (n-del-start)).reverse.map fun k =>
      Action.move o (k+del-1) (k+ins-1)
  else []

theorem slide_eq (bound : start+del ≤ n) :
    slide o n start del ins = movement o n start del ins := by
  unfold slide movement
  split
  · apply congrArg (List.append _)
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range',List.length_reverse]; omega
    intro i hi hj
    simp only [List.getElem_map,List.getElem_reverse,List.getElem_range',
      List.length_range',Nat.one_mul]
    simp only [List.length_map,List.length_range',List.length_reverse] at hi hj
    congr 1
    omega
  · split
    · apply List.ext_getElem
      · simp
      intro i hi hj
      simp only [List.getElem_map,List.getElem_reverse,List.getElem_range',
        List.length_range',Nat.one_mul]
      simp only [List.length_map,List.length_range',List.length_reverse] at hi hj
      congr 1 <;> omega
    · rfl

/-- An earlier destination is never the source of a later move. This
says nothing about collateral effects of a getter or a proxy trap. -/
theorem no_overlap (lt : i < j) :
    (ins < del → start+i+ins < start+j+del) ∧
    (ins > del → n-del-i-1+ins > n-del-j-1+del) := by omega

/-- Values converted to Numbers for property keys or explicit lengths. -/
def Action.numbers : Action → List Nat
  | .sparse _ _ i j | .move _ i j | .dense _ _ i j => [i,j]
  | .retain _ _ i | .erase _ i | .assign _ i _ | .insert _ i _ | .length _ i => [i]

def Safe (x : Action) : Prop := ∀ j ∈ x.numbers, j < 2^53

theorem safe_slide (small : n < 2^53) (room : n+ins-del < 2^53)
    (mem : x ∈ slide o n start del ins) : Safe x := by
  unfold slide at mem
  split at mem
  · rcases List.mem_append.mp mem with left|right
    · obtain ⟨k,pos,rfl⟩ := List.mem_map.mp left
      have := List.mem_range'_1.mp pos
      simp [Safe,Action.numbers]; omega
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp right
      simp [Safe,Action.numbers]; omega
  · split at mem
    · obtain ⟨k,pos,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range'_1.mp pos
      simp [Safe,Action.numbers]; omega
    · contradiction

theorem safe_schedule (bound : start+del ≤ n) (small : n < 2^53)
    (room : n+items.length-del < 2^53)
    (mem : x ∈ schedule o a n start del items form) : Safe x := by
  cases form with
  | splice =>
    simp only [schedule,mutation,List.mem_append,List.mem_singleton] at mem
    rcases mem with (((m|rfl)|sl)|assigned)|rfl
    · obtain ⟨i,pos,rfl⟩ := List.mem_map.mp m
      have := List.mem_range'_1.mp pos
      simp [Safe,Action.numbers]; omega
    · simp [Safe,Action.numbers]; omega
    · exact safe_slide small room sl
    · obtain ⟨⟨v,i⟩,pos,rfl⟩ := List.mem_map.mp assigned
      have : i < 0 + items.length := List.snd_lt_add_of_mem_zipIdx pos
      simp [Safe,Action.numbers]; omega
    · simp [Safe,Action.numbers]; omega
  | toSpliced =>
    simp only [schedule,copying,List.mem_append] at mem
    rcases mem with (front|insert)|back
    · obtain ⟨i,pos,rfl⟩ := List.mem_map.mp front
      have := List.mem_range'_1.mp pos
      simp [Safe,Action.numbers]; omega
    · obtain ⟨⟨v,i⟩,pos,rfl⟩ := List.mem_map.mp insert
      have : i < 0 + items.length := List.snd_lt_add_of_mem_zipIdx pos
      simp [Safe,Action.numbers]; omega
    · obtain ⟨i,pos,rfl⟩ := List.mem_map.mp back
      have := List.mem_range'_1.mp pos
      simp [Safe,Action.numbers]; omega

/-- Every scheduled integer is exactly representable as binary64.
In particular every ToString used for an indexed key has the unique
base-ten spelling of that integer, including on abrupt prefixes. -/
theorem exact_numbers (receiver : ArrayPublic.receiver δ r recv h m (.ok (o,n)))
    (chosen : counts δ r n args m c (.ok (start,del)))
    (room : n+(args.drop 2).length-del < 2^53)
    (mem : x ∈ schedule o a n start del (args.drop 2) form)
    (use : i ∈ x.numbers) :
    Index.At (Number.ofInt i) i ∧
      ∃ key, Index.Spelling key i ∧ render i = success key := by
  have small := safe_schedule (valid chosen) (ArrayPublic.bound receiver) room mem i use
  obtain ⟨s,rep⟩ := Number.ToString.total (Number.ofInt i) decimal
  have digits := Index.ofInt_digits i small rep
  refine ⟨Index.at_ofInt i small,.str s,⟨s,rfl,digits⟩,?_⟩
  funext before after out
  apply propext
  constructor
  · rintro ⟨rfl,t,fmt,rfl⟩
    have eq : t = s := Subtype.ext ((Index.ofInt_digits i small fmt).trans digits.symm)
    subst t
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,s,rep,rfl⟩

end Ecma262.Runtime.ArraySplice
