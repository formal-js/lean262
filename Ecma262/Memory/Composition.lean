module

public import Ecma262.Memory

@[expose] public section

namespace Ecma262.Memory.Execution

variable {E : Type} {x : Execution E} {ws : List E} {bs cs : Bytes} {i : Nat}

/-- Recursively composing a read-modify-write event cannot produce
two different byte lists, even when it occurs at several positions. -/
theorem Compose.unique (left : x.Compose i ws bs) (right : x.Compose i ws cs) : bs = cs := by
  induction left generalizing cs with
  | nil => cases right; rfl
  | write hw atByte _ ih =>
    cases right with
    | write hw' atByte' rest =>
      rw [hw] at hw'
      cases hw'
      rw [ih rest,Option.some.inj (atByte.symm.trans atByte')]
    | rmw hw' => rw [hw] at hw'; contradiction
  | rmw hw _ atByte _ readIH tailIH =>
    cases right with
    | write hw' => rw [hw] at hw'; contradiction
    | rmw hw' prior atByte' rest =>
      rw [hw] at hw'
      cases hw'
      rw [←readIH prior] at atByte'
      rw [tailIH rest,Option.some.inj (atByte.symm.trans atByte')]

theorem value_unique (a : x.valueOfRead e bs) (b : x.valueOfRead e cs) : bs = cs := by
  obtain ⟨_,r,ha,ra⟩ := a
  obtain ⟨_,s,hb,rb⟩ := b
  cases Option.some.inj (ha.symm.trans hb)
  exact ra.unique rb

def produced (x : Execution E) (w : E) : Bytes :=
  match x.event w with
  | .write _ _ _ payload => payload
  | .rmw _ payload op => op (x.chosen w) payload
  | _ => []

def atAddress (x : Execution E) (w : E) (addr : Nat) : Option (Fin 256) :=
  match (x.event w).region with
  | some r => (x.produced w)[addr - r.start]?
  | none => none

theorem Compose.byte (valid : x.validChosen) (comp : x.Compose i ws bs)
    (hit : ws[j]? = some w) : bs[j]? = x.atAddress w (i+j) := by
  induction comp generalizing j with
  | nil => simp at hit
  | write hw atByte _ ih =>
    cases j with
    | zero =>
      cases hit
      simp [atAddress,produced,hw,Event.region,atByte]
    | succ j =>
      rw [List.getElem?_cons_succ,←Nat.add_assoc,Nat.add_right_comm]
      exact ih hit
  | rmw hw read atByte _ _ tailIH =>
    cases j with
    | zero =>
      cases hit
      have eq := value_unique ⟨by rw [hw]; trivial,_,by rw [hw]; rfl,read⟩
        (valid _ (by rw [hw]; trivial))
      rw [eq] at atByte
      simp [atAddress,produced,hw,Event.region,atByte]
    | succ j =>
      rw [List.getElem?_cons_succ,←Nat.add_assoc,Nat.add_right_comm]
      exact tailIH hit


theorem chosen_byte (valid : x.validChosen) (reads : (x.event a).reads)
    (range : (x.event a).region = some r) (hit : (x.sources a)[j]? = some w) :
    (x.chosen a)[j]? = x.atAddress w (r.start+j) := by
  obtain ⟨_,s,reg,comp⟩ := valid a reads
  cases Option.some.inj (reg.symm.trans range)
  exact comp.byte valid hit

/-- A read marked NoTear, whose contributing events are themselves
NoTear and cover exactly the same range, has only one source. -/
theorem one_source (v : x.Valid) (reads : (x.event a).reads)
    (reg : (x.event a).region = some r) (nonempty : 0 < r.size)
    (nt : (x.event a).noTear)
    (same : ∀ w ∈ x.sources a, (x.event w).region = some r ∧ (x.event w).noTear) :
    ∃ w, x.readsFrom a w ∧ ∀ b ∈ x.sources a, b = w := by
  have src (w) (mem : w ∈ x.sources a) : x.readsFrom a w :=
    ⟨reads,mem,by simp [shared,(same w mem).1]⟩
  have len := (v.sourcesOk a r reads reg).1
  have pos : 0 < (x.sources a).length := len.symm ▸ nonempty
  obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos pos
  refine ⟨w,src w mem,?_⟩
  intro b h
  obtain ⟨br,bnt⟩ := same b h
  obtain ⟨wr,wnt⟩ := same w mem
  exact v.tear a b w nt (src b h) bnt ⟨r,reg,br⟩ ⟨r,wr,br⟩ wnt (src w mem)

theorem full_copy (v : x.Valid) (reads : (x.event a).reads)
    (reg : (x.event a).region = some r) (all : ∀ b ∈ x.sources a, b = w)
    (dest : (x.event w).region = some r) (size : (x.produced w).length = r.size) :
    x.chosen a = x.produced w := by
  have len := x.chosen_size v a r reads reg
  apply List.ext_getElem (len.trans size.symm)
  intro j ha hw
  have hj : j < (x.sources a).length := by rw [(v.sourcesOk a r reads reg).1]; omega
  have hit : (x.sources a)[j]? = some w := by
    rw [List.getElem?_eq_getElem hj,all _ (List.getElem_mem hj)]
  have byte := chosen_byte v.chosenOk reads reg hit
  simpa only [atAddress,dest,Nat.add_sub_cancel_left,List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hw,Option.some.injEq] using byte

/-- A full-width sequentially consistent source is the last
sequentially consistent write on this range before the read, in
every admissible memory order. -/
theorem latest (v : x.Valid) (read : (x.event a).reads)
    (reg : (x.event a).region = some r) (pos : 0 < r.size)
    (nt : (x.event a).noTear) (sc : (x.event a).sc)
    (aligned : ∀ w ∈ x.sources a, (x.event w).region = some r ∧
      (x.event w).noTear ∧ (x.event w).sc ∧ (x.produced w).length = r.size) :
    ∃ w, w ∈ x.sources a ∧ x.chosen a = x.produced w ∧ x.hb w a ∧
      ∀ mo, x.memoryOrder mo → mo w a ∧ ∀ b, (x.event b).writes → (x.event b).sc →
        (x.event b).region = some r → mo b a → b = w ∨ mo b w := by
  obtain ⟨w,src,all⟩ := one_source v read reg pos nt
    (fun b mem => ⟨(aligned b mem).1,(aligned b mem).2.1⟩)
  obtain ⟨wr,_,wsc,size⟩ := aligned w src.2.1
  have eq : x.equalRange a w := ⟨r,reg,wr⟩
  have hb := (x.sc_visibility v a w src sc wsc eq).1
  refine ⟨w,src.2.1,full_copy v read reg all wr size,hb,?_⟩
  intro mo legal
  refine ⟨legal.2.1 _ _ hb,?_⟩
  intro b write bsc br ba
  by_cases same : b = w
  · exact .inl same
  rcases legal.1.2 b w same with bw|wb
  · exact .inr bw
  exact False.elim (x.sc_no_intervening mo legal a w b src (.inl ⟨src,sc,wsc,eq⟩)
    write bsc ⟨r,br,reg⟩ ⟨wb,ba⟩)

end Ecma262.Memory.Execution
