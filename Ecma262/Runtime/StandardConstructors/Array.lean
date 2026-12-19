module

public import Ecma262.Runtime.StandardConstructors.Entries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

open TemplateAudit (Arrays Exact)
open ArrayInstances
open DestructuringAudit.Fresh (Ready install data lengthAfter newLength)
open ArrayLiteralAudit (extended)
set_option exponentiation.threshold 2200

namespace Array
variable {c : Cell} {n i : Nat} {vs : List Value}


private theorem allocated (r : Realm) (small : n < 2^32) (free : h.objects o = none) :
    Runs δ h (arrayCreate r n (some proto)) (h.set o (initial r n (some proto))) (.ok o) := by
  rw [create_iff,ite_eq_left small]
  exact ⟨o,free,rfl,rfl⟩

/-- A single Number means a length, with no elements. Negative zero
is expressly accepted by SameValueZero. -/
def admissible (z : Number) : Prop :=
  z = Number.negZero ∨ ∃ n : Nat, n < 2^32 ∧ z = Number.ofInt n

theorem numeric (arrays : Arrays δ) (z : Number)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) :
    let c := initial r 0 (some proto)
    let next := mid.set o c
    let last := extended c z.toUint32
    (admissible z →
      Runs δ h (create r nt [.number z] .array) (next.set o last) (.ok o) ∧
      Contents proto z.toUint32 [] last) ∧
    (¬admissible z →
      Runs δ h (create r nt [.number z] .array) next (.error (.fault .rangeError))) := by
  intro c next last
  have make := allocated (δ := δ) (proto := proto) r (n := 0) (by decide) free
  have bound : 0 + z.toUint32 < 2^32 := by rw [Nat.zero_add]; exact z.bits.isLt
  have update := length_set arrays (Heap.get_set mid o c)
    (fresh r proto (n := 0) (by decide)) z.toUint32 bound
  simp only [Nat.zero_add,Int.natCast_zero,Int.zero_add] at update
  constructor
  · intro allowed
    refine ⟨?_,update.2⟩
    apply Runs.bind_normal parent
    apply Runs.bind_normal make
    simp only [arrayLengthArgument,ite_eq_left ((valid_number z).mpr allowed)]
    exact Runs.bind_normal (k := fun _ => .done o) update.1 .done
  · intro bad
    apply Runs.bind_normal parent
    apply Runs.bind_normal make
    simp only [arrayLengthArgument,ite_eq_right (mt (valid_number z).mp bad)]
    exact .done

theorem singleton (arrays : Arrays δ) (v : Value) (other : v.kind ≠ .number)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) :
    ∃ last cell, Runs δ h (create r nt [v] .array) last (.ok o) ∧
      last.objects o = some cell ∧ Contents proto 1 [v] cell := by
  let c := initial r 0 (some proto)
  have make := allocated (δ := δ) (proto := proto) r (n := 0) (by decide) free
  have state := fresh r proto (n := 0) (by decide)
  obtain ⟨s,render⟩ := Number.ToString.total (Number.ofInt (0 : Nat)) decimal
  have idx := (DestructuringAudit.Fresh.array_index render).mpr ⟨rfl,by decide⟩
  have keyEq := index_unique idx (show Ordinary.arrayIndex (key "0") = some 0 from by decide +kernel)
  have one := state.add v idx render
  have wrote := (state.ready.definition arrays (Heap.get_set mid o c) render v).run
  let next := install c 0 0 (.str s) v
  let h₁ := (mid.set o c).set o next
  have update := length_set arrays (Heap.get_set (mid.set o c) o next)
    (n := 1) one 0 (by decide)
  refine ⟨_,_,?_,Heap.get_set h₁ o _,update.2⟩
  apply Runs.bind_normal parent
  apply Runs.bind_normal make
  have write : Runs δ (mid.set o c) (createDataPropertyOrThrow o (key "0") v) h₁ (.ok ()) := by
    rw [← keyEq]; exact wrote
  have run := Runs.bind_normal (k := fun _ => Program.bind
    (set o lengthKey (.number (Number.ofInt 1)) true) (fun _ => .done o)) write
    (Runs.bind_normal update.1 .done)
  cases v <;> first | exact run | exact False.elim (other rfl)

theorem many (arrays : Arrays δ) (a b : Value) (rest : List Value)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) (small : (a::b::rest).length < 2^32) :
    ∃ last cell, Runs δ h (create r nt (a::b::rest) .array) last (.ok o) ∧
      last.objects o = some cell ∧ Contents proto (a::b::rest).length (a::b::rest) cell := by
  have make := allocated (δ := δ) (proto := proto) r small free
  obtain ⟨last,cell,done,found,state⟩ := filled arrays (Heap.get_set mid o _)
    (fresh r proto small) (a::b::rest) (by simp)
  refine ⟨last,cell,?_,found,state⟩
  apply Runs.bind_normal parent
  exact Runs.bind_normal make done.run

theorem excessive (a b : Value) (rest : List Value)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (large : 2^32 ≤ (a::b::rest).length) :
    Runs δ h (create r nt (a::b::rest) .array) mid (.error (.fault .rangeError)) := by
  apply Runs.bind_normal parent
  apply Runs.bind_abrupt
  rw [create_iff,ite_eq_right (Nat.not_lt.mpr large)]
  exact ⟨rfl,rfl⟩

end Array

end Ecma262.Runtime.StandardConstructors
