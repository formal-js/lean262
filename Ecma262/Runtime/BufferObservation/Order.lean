module

public import Ecma262.Runtime.BufferObservation.Sources

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferObservation
open Memory Sharing
open Sharing.Grow (Request)
open Buffer (endian unpack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {E : Type} {x : Execution E} {ps : Ledger} {mo : Rel E}
  {a u w v y first : E} {little : Bool} {i n m cap k : Nat}

namespace Block
variable (B : Block x ps i cap little)
include B

/-- Without handled host writes, the only updates after installation
are successful exchanges. The memory-order axiom gives each SC write
a finite list covering the earlier reads on this range. Following
the RMW chain removes at least one read at each step. No finiteness of
the agent population, complete execution or memory order is needed. -/
private theorem fallback_bound (valid : x.Valid) (order : x.memoryOrder mo)
    (standard : ∀ y, Store x i y → y = B.first ∨ Exchange x i cap little y)
    (left : Store x i u) (right : Store x i w) (uw : mo u w) :
    written x little u ≤ written x little w := by
  classical
  let Covers (ys : List E) (y : E) :=
    ∀ z, Read x i z → mo z y → z ∈ ys
  obtain ⟨prior,all⟩ := order.2.2.2 w right.1 right.2.1
  suffices ∀ fuel : Nat, ∀ ys : List E, ys.length ≤ fuel → ∀ v, Store x i v →
      mo u v → Covers ys v → written x little u ≤ written x little v by
    apply this prior.length prior (Nat.le_refl _) w right uw
    exact fun z rd => all z rd.1 ⟨_,rd.2.2,right.2.2⟩
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro ys size v wr uv covered
    have tr := order.1.1.2
    rcases standard v wr with rfl|⟨old,new,increase,capNew,chosen,ev⟩
    · rcases standard u left with rfl|⟨_,_,_,_,_,ev⟩
      · exact Nat.le_refl _
      · have read : Read x i u := ⟨by rw [ev]; trivial,left.2⟩
        exact False.elim (order.1.1.1 u
          (tr _ _ _ uv (order.2.1 _ _ (B.published u read))))
    have rd : Read x i v := ⟨by rw [ev]; trivial,wr.2⟩
    obtain ⟨z,mem,wrote,bytes,hb,_,_,latest⟩ := B.exact_read valid rd
    have zw := order.2.1 _ _ hb
    have less : written x little z < written x little v := by
      have bound := Nat.lt_of_le_of_lt capNew B.bounded
      unfold written
      rw [← bytes,chosen,encoded (Nat.lt_trans increase bound)]
      simp only [Execution.produced,ev,encoded bound]
      exact increase
    apply Nat.le_trans _ (Nat.le_of_lt less)
    rcases latest mo order u left uv with eq|uz
    · exact Nat.le_of_eq (congrArg _ eq)
    rcases standard z wrote with initial|⟨_,_,_,_,_,zEvent⟩
    · subst z
      rcases standard u left with rfl|⟨_,_,_,_,_,uEvent⟩
      · exact Nat.le_refl _
      · have urd : Read x i u := ⟨by rw [uEvent]; trivial,left.2⟩
        exact False.elim (order.1.1.1 u
          (tr _ _ _ uz (order.2.1 _ _ (B.published u urd))))
    have zrd : Read x i z := ⟨by rw [zEvent]; trivial,wrote.2⟩
    have present := covered z zrd zw
    have smaller : (ys.erase z).length < fuel := by
      have nz : 0 < ys.length := List.length_pos_of_mem present
      rw [List.length_erase_of_mem present]
      omega
    apply ih _ smaller (ys.erase z) (Nat.le_refl _) z wrote uz
    intro d read dz
    have ne : d ≠ z := by rintro rfl; exact order.1.1.1 _ dz
    exact (List.mem_erase_of_ne ne).mpr (covered d read (tr _ _ _ dz zw))

/-- Host growth contract and the pure CAS argument give the same
observable law. In the former case we use the one joint order from the
global witness, including for the fallback operations. -/
theorem ordered (valid : Consistent x ps) :
    ∃ mo, x.memoryOrder mo ∧ ∀ u w, Store x i u → Store x i w → mo u w →
      written x little u ≤ written x little w := by
  obtain ⟨mo,order,hosts⟩ := valid.growth
  refine ⟨mo,order,?_⟩
  by_cases used : ∃ v, Handled x ps i cap little v
  · obtain ⟨v,call,recorded,block,_⟩ := used
    have inc := (hosts _ _ _ recorded).increasing
    rw [block] at inc
    exact fun _ _ left right => inc _ _ _ _ left.written_eq right.written_eq
  · have standard (v) (st : Store x i v) : v = B.first ∨ Exchange x i cap little v := by
      rcases B.full st with init|cas|host
      · exact .inl init
      · exact .inr cas
      · exact False.elim (used ⟨_,host⟩)
    exact fun _ _ => B.fallback_bound valid.memory order standard

theorem monotone (valid : Consistent x ps)
    (left : Read x i a) (right : Read x i v) (before : x.hb a v) :
    observed x little a ≤ observed x little v := by
  obtain ⟨mo,order,inc⟩ := B.ordered valid
  obtain ⟨u,_,wu,atLeft,hb,_,_,_⟩ := B.exact_read valid.memory left
  obtain ⟨w,_,ww,atRight,_,_,_,latest⟩ := B.exact_read valid.memory right
  unfold observed
  rw [atLeft,atRight]
  rcases latest mo order _ wu (order.2.1 _ _ (.trans hb before)) with eq|uw
  · rw [eq]; exact Nat.le_refl _
  · exact inc _ _ wu ww uw

theorem limits (valid : Consistent x ps) (rd : Read x i a) :
    B.initial ≤ observed x little a ∧ observed x little a ≤ cap := by
  obtain ⟨mo,order,inc⟩ := B.ordered valid
  obtain ⟨w,_,ww,bytes,_,limit,_,latest⟩ := B.exact_read valid.memory rd
  unfold observed
  rw [bytes,← B.first_value]
  refine ⟨?_,limit⟩
  rcases latest mo order _ B.first_store (order.2.1 _ _ (B.published _ rd)) with eq|fw
  · rw [eq]; exact Nat.le_refl _
  · exact inc _ _ B.first_store ww fw

end Block
end Ecma262.Runtime.BufferObservation
