module

public import Ecma262.Runtime.AtomicModification.Operational

@[expose] public section

namespace Ecma262.Runtime.AtomicModification
open Memory

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {E : Type} {x : Execution E} {e w a b : E} {r : Region} {old payload : Bytes}
    {op : ModifyBytes} {logs : Nat → List MemoryEntry} {agent : Nat}

/-- Attach the runtime record to the one candidate-execution occurrence
at its position. Raw bytes are the value of *that same occurrence's*
read, even when two events have identical fields. -/
structure Read (x : Execution E) (e : E) (r : Region) (old : Bytes) : Prop where
  reads : (x.event e).reads
  sc : (x.event e).sc
  noTear : (x.event e).noTear
  region : (x.event e).region = some r
  chosen : x.chosen e = old
  composed : x.Compose r.start (x.sources e) old

structure Update (x : Execution E) (e : E) (r : Region) (old payload : Bytes) (op : ModifyBytes)
    : Prop extends Read x e r old where
  event : x.event e = .rmw r payload op

theorem Update.writes (h : Update x e r old payload op) : (x.event e).writes := by
  rw [h.event]; trivial

theorem Update.result (h : Update x e r old payload op) : x.produced e = op old payload := by
  simp only [Execution.produced,h.event,h.chosen]

theorem Read.only_value (h : Read x e r old) {bs : Bytes} (val : x.valueOfRead e bs) :
    bs = old :=
  Execution.value_unique val ⟨h.reads,r,h.region,h.composed⟩

/-- A byte sourced from the update can only be a byte of the complete
modifier result. This includes partial and overlapping reads. No choice
of a different read value is available for a second byte of the result. -/
theorem Update.observed (h : Update x e r old payload op) (v : x.Valid)
    {s : Region} {j : Nat} (reads : (x.event a).reads) (range : (x.event a).region = some s)
    (source : (x.sources a)[j]? = some e) :
    (x.chosen a)[j]? = (op old payload)[s.start+j-r.start]? := by
  rw [Execution.chosen_byte v.chosenOk reads range source,Execution.atAddress,h.region,h.result]

/-- NoTear excludes a competing equal-range NoTear writer when the
update was a source. The draft does allow unequal-range overlaps. -/
theorem Update.no_competitor (h : Update x e r old payload op) (v : x.Valid)
    (read : x.readsFrom a e) (range : (x.event a).region = some r) (nt : (x.event a).noTear)
    (other : x.readsFrom a w) (same : (x.event w).region = some r) (whole : (x.event w).noTear) :
    e = w :=
  v.tear a e w nt read h.noTear ⟨r,range,h.region⟩ ⟨r,same,h.region⟩ whole other

theorem Update.full (h : Update x e r old payload op) (v : x.Valid)
    (read : x.readsFrom a e) (range : (x.event a).region = some r) (nt : (x.event a).noTear)
    (aligned : ∀ b ∈ x.sources a, (x.event b).region = some r ∧ (x.event b).noTear)
    (size : (op old payload).length = r.size) : x.chosen a = op old payload := by
  have all (w) (mem : w ∈ x.sources a) : w = e := by
    obtain ⟨wr,wt⟩ := aligned w mem
    exact (h.no_competitor v read range nt ⟨read.1,mem,by simp [Execution.shared,wr]⟩ wr wt).symm
  exact (Execution.full_copy v read.1 range all h.region (h.result.symm ▸ size)).trans h.result

theorem Read.latest (h : Read x e r old) (v : x.Valid) (pos : 0 < r.size)
    (aligned : ∀ w ∈ x.sources e, (x.event w).region = some r ∧
      (x.event w).noTear ∧ (x.event w).sc ∧ (x.produced w).length = r.size) :
    ∃ w, w ∈ x.sources e ∧ old = x.produced w ∧ x.hb w e ∧
      ∀ mo, x.memoryOrder mo → mo w e ∧ ∀ b, (x.event b).writes → (x.event b).sc →
        (x.event b).region = some r → mo b e → b = w ∨ mo b w := by
  rw [← h.chosen]
  exact Execution.latest v h.reads h.region pos h.noTear h.sc aligned

/-- Two distinct RMW events cannot both consume the same equal-range
SC source. Whichever occurs first would intervene before the second.
This argument does not assume that the rest of the execution is SC. -/
theorem Update.exclusive {bs ys : Bytes} {f : ModifyBytes}
    (left : Update x a r old payload op) (right : Update x b r bs ys f)
    (v : x.Valid) (sc : (x.event w).sc) (region : (x.event w).region = some r)
    (first : x.readsFrom a w) (second : x.readsFrom b w) : a = b := by
  apply Classical.byContradiction; intro ne
  obtain ⟨mo,m⟩ := v.sequential
  have l : x.synchronizes w a := .inl ⟨first,left.sc,sc,r,left.region,region⟩
  have g : x.synchronizes w b := .inl ⟨second,right.sc,sc,r,right.region,region⟩
  rcases m.1.2 a b ne with ab|ba
  · exact x.sc_no_intervening mo m b w a second g left.writes left.sc
      ⟨r,left.region,right.region⟩ ⟨m.2.1 _ _ (.edge (.inr (.inl l))),ab⟩
  · exact x.sc_no_intervening mo m a w b first l right.writes right.sc
      ⟨r,right.region,left.region⟩ ⟨m.2.1 _ _ (.edge (.inr (.inl g))),ba⟩

/-- The event prior to embedding in a complete trace is located by the
length of the prior list. Later events at the same agent are unrestricted. -/
def Occurs (x : Execution E) (a i : Nat) (P : E → Prop) :=
  ∃ e, x.agent e = a ∧ x.index e = i ∧ P e ∧
    ∀ f, x.agent f = a → x.index f = i → f = e

variable {pre post : List MemoryEntry}

theorem generated_update (gen : Generated x logs) (v : x.Valid)
    (trace : logs agent = pre ++ [⟨.rmw r payload op,old⟩] ++ post) :
    Occurs x agent pre.length (fun e => Update x e r old payload op) := by
  have atIndex : (logs agent)[pre.length]? = some ⟨.rmw r payload op,old⟩ := by
    rw [trace,List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨e,ha,hi,⟨ev,value⟩,unique⟩ := gen.event_unique atIndex
  change x.event e = .rmw r payload op at ev
  have reads : (x.event e).reads := by rw [ev]; trivial
  have range : (x.event e).region = some r := by rw [ev]; rfl
  obtain ⟨_,_,reg,compose⟩ := v.chosenOk e reads
  cases Option.some.inj (reg.symm.trans range)
  exact ⟨e,ha,hi,⟨⟨reads,by rw [ev]; trivial,by rw [ev]; trivial,range,value trivial,
    (show x.chosen e = old from value trivial) ▸ compose⟩,ev⟩,unique⟩

theorem generated_miss (gen : Generated x logs) (v : x.Valid)
    (trace : logs agent = pre ++ [⟨.read r true true,old⟩] ++ post) :
    Occurs x agent pre.length (fun e => Read x e r old ∧
      ¬ (x.event e).writes ∧ ∀ a, ¬x.readsFrom a e) := by
  have atIndex : (logs agent)[pre.length]? = some ⟨.read r true true,old⟩ := by
    rw [trace,List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨e,ha,hi,⟨ev,value⟩,unique⟩ := gen.event_unique atIndex
  change x.event e = .read r true true at ev
  have reads : (x.event e).reads := by rw [ev]; trivial
  have range : (x.event e).region = some r := by rw [ev]; rfl
  obtain ⟨_,_,reg,compose⟩ := v.chosenOk e reads
  cases Option.some.inj (reg.symm.trans range)
  have no : ¬(x.event e).writes := by rw [ev]; exact id
  refine ⟨e,ha,hi,⟨⟨reads,by rw [ev]; trivial,by rw [ev]; trivial,range,value trivial,
    (show x.chosen e = old from value trivial) ▸ compose⟩,no,?_⟩,unique⟩
  rintro a ⟨rd,mem,_⟩
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,s,here,_⟩ := v.chosenOk a rd
  exact no ((v.sourcesOk a s rd here).2.2 j e hit).1

end Ecma262.Runtime.AtomicModification
