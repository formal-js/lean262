module

public import Ecma262.Memory.Sequential.Decision

@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} {x y : Execution (Fin n)} {a v w : Fin n} {loc : Nat}
  {b c : Fin 256}

/-- In one agent there is a total order on earlier writes. Coherence
forces the latest contributor, independently at every addressed byte. -/
theorem Byte.unique (same : x.event = y.event) (left : Byte x a loc v b)
    (right : Byte y a loc w c) : v = w := by
  obtain ⟨va,vw,vc,_,lv⟩ := left
  obtain ⟨wa,ww,wc,_,lw⟩ := right
  rw [same] at vw vc
  rw [←same] at ww wc
  rcases Nat.lt_trichotomy v.val w.val with lt|eq|gt
  · exact False.elim (lv w lt wa ww wc)
  · exact Fin.ext eq
  · exact False.elim (lw v gt va vw vc)

theorem forced_sources (one : Local x) (other : Local y)
    (left : x.Valid) (right : y.Valid) (same : x.event = y.event)
    (reads : (x.event a).reads) : x.sources a = y.sources a := by
  obtain ⟨r,reg⟩ := read_region reads
  obtain ⟨len,bytes⟩ := ((one.checked left).2 _ reads).regular reg
  rw [same] at reads reg
  obtain ⟨size,values⟩ := ((other.checked right).2 _ reads).regular reg
  apply List.ext_getElem (len.trans size.symm)
  intro i l r
  obtain ⟨_,lhs⟩ := bytes.at_index (List.getElem?_eq_getElem l)
  obtain ⟨_,rhs⟩ := values.at_index (List.getElem?_eq_getElem r)
  exact lhs.unique same rhs

/-- Transport a complete recursive byte composition through an agreement
on event fields and read sources. This also transports every nested RMW. -/
theorem transfer (same : x.event = y.event)
    (agree : ∀ e, (x.event e).reads → x.sources e = y.sources e)
    (comp : x.Compose i ws bs) : y.Compose i ws bs := by
  induction comp with
  | nil => exact .nil
  | write ev atByte _ ih =>
    rw [same] at ev
    exact .write ev atByte ih
  | rmw ev _ atByte _ previous rest =>
    rw [agree _ (by rw [ev];trivial)] at previous
    rw [same] at ev
    exact .rmw ev previous atByte rest

theorem forced_values (one : Local x) (other : Local y)
    (left : x.Valid) (right : y.Valid) (same : x.event = y.event)
    (reads : (x.event a).reads) : x.chosen a = y.chosen a := by
  have agree := fun e h => forced_sources (a := e) one other left right same h
  obtain ⟨_,r,reg,comp⟩ := left.chosenOk a reads
  have copied := transfer same agree comp
  rw [agree a reads] at copied
  rw [same] at reads reg
  exact value_unique ⟨reads,r,reg,copied⟩ (right.chosenOk a reads)

end Ecma262.Memory.Sequential
