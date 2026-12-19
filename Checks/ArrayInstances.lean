import Ecma262.Runtime.ArrayInstances

namespace Checks.ArrayInstances
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ArrayInstances
open Ecma262.Runtime.Invariants (arrayObject)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell} {r : Realm}

example (fresh : h.objects o = none) :
    let a := initial r 4294967295
    Runs δ h (arrayCreate r 4294967295) (h.set o a) (.ok o) ∧
    a.base.prototype = some r.arrayProto ∧
    a.base.own lengthKey = some (lengthProp 4294967295 true) ∧
    a.base.order = [lengthKey] := by
  exact ⟨create_iff.mpr (by rw [ite_eq_left (by decide)]; exact ⟨o,fresh,rfl,rfl⟩),
    rfl,array_new_length _ _,rfl⟩

example (r : Realm) (p : Option ObjectId) :
    Runs δ h (arrayCreate r 4294967296 p) h (.error (.fault .rangeError)) := by
  rw [create_iff,ite_eq_right (by decide)]
  exact ⟨rfl,rfl⟩

example (r : Realm) (n : Nat) (bound : n < 2^32) (o : ObjectId) (receiver : Value)
    (idx : Ordinary.arrayIndex k = some i) :
    let after := h.set o (initial r n)
    let dispatch := ecmaDispatch r
    ∀ out, Runs dispatch after (invoke o (.get k receiver)) h' out ↔
      Runs dispatch after (invoke r.arrayProto (.get k receiver)) h' out := by
  intro after dispatch out
  have init := initial_properties r none bound
  exact inherited (h.get_set o (initial r n)) (ecma_array r {} {} none after o init.1)
    (init.2.2.2.2.2 _ (not_length idx)) rfl

def locked : Property := ⟨.data (.boolean false) true,true,false⟩
def removable : Property := ⟨.data (.boolean true) true,true,true⟩

/-- The two protected indices are inserted out of order, interspersed
with configurable indices on both sides of the larger blocker. -/
def sparse :=
  let b := (arrayBase none 9).put (key "6") locked
  let b := b.put (key "8") removable
  let b := b.put (key "3") locked
  let b := b.put (key "7") removable
  let b := b.put (key "5") removable
  b.put (key "4294967295") removable

theorem shape_sparse : Shape sparse 9 true := by
  refine ⟨by decide,by decide +kernel,?_⟩
  intro k i idx present
  have notLength := not_length idx
  simp only [sparse,Ordinary.put,arrayBase,Ordinary.create,notLength, ↓reduceIte] at present
  repeat' first | split at present | contradiction
  all_goals
    subst k
    first
    | rw [show Ordinary.arrayIndex (key "4294967295") = none by decide +kernel] at idx
      contradiction
    | rw [show Ordinary.arrayIndex (key "6") = some 6 by decide +kernel] at idx
    | rw [show Ordinary.arrayIndex (key "8") = some 8 by decide +kernel] at idx
    | rw [show Ordinary.arrayIndex (key "3") = some 3 by decide +kernel] at idx
    | rw [show Ordinary.arrayIndex (key "7") = some 7 by decide +kernel] at idx
    | rw [show Ordinary.arrayIndex (key "5") = some 5 by decide +kernel] at idx
  all_goals cases idx; decide

theorem six_fixed : FixedAt sparse 6 :=
  ⟨key "6",locked,by decide +kernel,by decide +kernel,rfl⟩

theorem six_largest (j : Nat) (fixed : FixedAt sparse j) : j ≤ 6 := by
  obtain ⟨k,p,idx,found,lock⟩ := fixed
  have bound := shape_sparse.elements k j idx (by simp [found])
  have notSeven : j ≠ 7 := by
    rintro rfl
    have eq := index_unique idx (k := k) (j := key "7") (by decide +kernel)
    subst k
    rw [show sparse.own (key "7") = some removable by decide +kernel] at found
    cases found; cases lock
  have notEight : j ≠ 8 := by
    rintro rfl
    have eq := index_unique idx (k := k) (j := key "8") (by decide +kernel)
    subst k
    rw [show sparse.own (key "8") = some removable by decide +kernel] at found
    cases found; cases lock
  omega

example :
    let change := resize sparse 9 true {} 2 (some false)
    change.1 = false ∧
    change.2.own lengthKey = some (lengthProp 7 false) ∧
    change.2.own (key "8") = none ∧ change.2.own (key "7") = none ∧
    change.2.own (key "6") = some locked ∧ change.2.own (key "5") = some removable ∧
    change.2.own (key "3") = some locked ∧
    change.2.own (key "4294967295") = some removable := by
  obtain ⟨fail,res⟩ := stopped_at_largest (d := {}) (w := some false)
    shape_sparse (n := 2) (by decide) ⟨⟨rfl,rfl⟩,.inl rfl⟩ six_fixed six_largest (by decide)
  refine ⟨fail,res.shape.length,res.removed (i := 8) (by decide +kernel) (by decide),
    res.removed (i := 7) (by decide +kernel) (by decide),?_,?_,?_,?_⟩
  all_goals
    rw [res.kept _ (by decide +kernel) (by intro i idx; revert i; decide +revert +kernel)]
    decide +kernel

example :
    let change := resize sparse 9 true {} 7 (some false)
    change.1 = true ∧ change.2.own lengthKey = some (lengthProp 7 false) ∧
    change.2.own (key "8") = none ∧ change.2.own (key "7") = none ∧
    change.2.own (key "6") = some locked := by
  obtain ⟨t,res⟩ := resize_accepted (d := {}) (w := some false)
    shape_sparse (n := 7) (by decide) ⟨⟨rfl,rfl⟩,.inl rfl⟩
  have ok := res.success.mpr (fun j fixed => Nat.lt_succ_of_le (six_largest j fixed))
  have eq : t = 7 := res.stop.resolve_right (fun no => by rw [ok] at no; cases no.1) |>.2
  subst t
  refine ⟨ok,res.shape.length,res.removed (i := 8) (by decide +kernel) (by decide),
    res.removed (i := 7) (by decide +kernel) (by decide),?_⟩
  rw [res.kept _ (by decide +kernel) (by intro i idx; revert i; decide +revert +kernel)]
  decide +kernel

example (shape : Shape c.base n false) :
    resize c.base n false {} n (some true) = (false,c.base) := by
  apply resize_rejected shape shape.bound
  simp [Admissible]

example (shape : Shape c.base n true) (bound : m < 2^32) :
    resize c.base n true { enumerable := some true } m none = (false,c.base) := by
  apply resize_rejected shape bound
  simp [Admissible,Attributes]

example (live : h.objects o = some c) (shape : Shape c.base old x)
    (fields : d.fields = .data (some (.number .negZero)) w) :
    Runs δ h (arraySetLength r o c d) h' out ↔
      let result := resize c.base old x d 0 w
      h' = h.set o {c with base := result.2} ∧ out = .ok result.1 := by
  rw [set_number_iff live shape fields,ite_eq_left ((valid_number _).mpr (.inl rfl)),
    show Number.negZero.toUint32 = 0 by decide +kernel]

example (live : h.objects o = some c) (shape : Shape c.base old x)
    (fields : d.fields = .data (some (.number .nan)) w) :
    Runs δ h (arraySetLength r o c d) h (.error (.fault .rangeError)) := by
  rw [set_number_iff live shape fields,ite_eq_right (by decide +kernel)]
  exact ⟨rfl,rfl⟩

example (live : h.objects o = some c) (shape : Shape c.base old x)
    (fields : d.fields = .data (some (.number (Number.ofInt 4294967296))) w) :
    Runs δ h (arraySetLength r o c d) h (.error (.fault .rangeError)) := by
  rw [set_number_iff live shape fields,ite_eq_right (by decide +kernel)]
  exact ⟨rfl,rfl⟩

example (live : h.objects o = some c) (shape : Shape c.base 0 false) (d : Descriptor) :
    Runs δ h (arrayDefine r o c (key "0") d) h (.ok false) := by
  rw [define_index live shape (i := 0) (by decide +kernel),ite_eq_left (by decide)]
  exact ⟨rfl,rfl⟩

def hidden : Descriptor := { fields := .data (some .null) none, enumerable := some false }

example (live : h.objects o = some c) (shape : Shape c.base 0 true)
    (ext : c.base.extensible = true) :
    let k := key "4294967294"
    let b := afterIndex (c.base.put k hidden.complete) 0 4294967294
    Runs δ h (arrayDefine r o c k hidden) (h.set o {c with base := b}) (.ok true) ∧
      Shape b 4294967295 true ∧ b.own k = some ⟨.data .null false,false,false⟩ ∧
      (4294967294,k) ∉ enumerableElements b := by
  intro k b
  have idx : Ordinary.arrayIndex k = some 4294967294 := by unfold k; decide +kernel
  have absent : c.base.own k = none := by
    apply Classical.byContradiction
    intro present
    have := shape.elements k _ idx present
    omega
  have val : hidden.validate c.base.extensible (c.base.own k) = some hidden.complete := by
    rw [absent,ext]; rfl
  have defined := define_element shape idx (by decide) val
  refine ⟨?_,defined.shape,defined.element,?_⟩
  · rw [define_index live shape idx,ite_eq_right (by decide),val]
    exact ⟨rfl,rfl⟩
  · intro mem
    obtain ⟨_,_,p,found,en⟩ := (enumerable_iff defined.shape r.options.roundUp).mp mem
    rw [defined.element] at found
    cases found
    cases en

end Checks.ArrayInstances
