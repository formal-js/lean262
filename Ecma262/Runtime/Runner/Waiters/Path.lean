module

public import Ecma262.Runtime.Runner.Waiters.Trace
public import Ecma262.Memory.Waiters.Extension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Waiters
open Memory Memory.Waiters

/-- Any timestamp actually used in a timeout transition must be the
value of a host time sample. Other ticks impose no clock constraint. -/
private theorem sample (protocol : Op.protocol a op) :
    ∃ clock : Date.Time, ∀ t, Op.sampled op = some t → t = clock.val := by
  have unused : ∀ {α} (op : Op α), op.sampled = none →
      ∃ clock : Date.Time, ∀ t, op.sampled = some t → t = clock.val :=
    fun op h => ⟨⟨0,by decide⟩,fun t e => by rw [h] at e; contradiction⟩
  cases op <;> try exact unused _ rfl
  case resume now =>
    cases now
    · exact unused _ rfl
    · obtain ⟨c,h⟩ := protocol
      exact ⟨c,fun _ e => (Option.some.inj e).symm.trans h.symm⟩
  case expire =>
    obtain ⟨c,h⟩ := protocol
    exact ⟨c,fun _ e => (Option.some.inj e).symm.trans h.symm⟩

def alone (s : State) : Scheduled := {cluster := s}

def AtTick (block : Bool) (s t : State) (now : Date.Time) :=
  Tick (fun _ => block) (fun _ => now.val) (alone s) (alone t)

theorem atTick (protocol : Op.protocol a op) (step : Step a i block s op t v flag) :
    ∃ now, AtTick block s t now := by
  obtain ⟨now,read⟩ := sample protocol
  have cleared : State.modify (alone s).waiting a none = (fun _ => none) := by
    funext k
    simp [State.modify,alone]
  have tick := Tick.run (s := alone s) (canBlock := fun _ => block)
    (clock := fun _ => now.val) (.inl rfl) protocol read step
  rw [cleared] at tick
  exact ⟨now,tick⟩

/-- At every tick the cluster contains precisely the synchronization
occurrences and incoming edges of the current event prefix. The path
stutters forever after the final transition. -/
structure Path (block : Bool) (size : Nat) (last : State) where
  endTime : Nat
  point : Nat → State
  pos : Nat → Nat
  clock : Nat → Date.Time
  start : point 0 = {}
  zero : pos 0 = 0
  tick : ∀ k, AtTick block (point k) (point (k+1)) (clock k)
  advances : ∀ k, pos (k+1) = pos k ∨ pos (k+1) = pos k + 1
  limit : ∀ k, pos k ≤ size
  tail : ∀ k, endTime ≤ k → point k = last ∧ pos k = size
  syncs : ∀ k ref, ref ∈ (point k).syncs ↔ ref ∈ last.syncs ∧ ref.index < pos k
  edges : ∀ k p q, (p,q) ∈ (point k).edges ↔ (p,q) ∈ last.edges ∧ q.index < pos k

namespace Path

def empty (block) : Path block 0 {} :=
  ⟨0,fun _ => {},fun _ => 0,fun _ => ⟨0,by decide⟩,rfl,rfl,fun _ => .idle,
    fun _ => .inl rfl,fun _ => Nat.le_refl _,fun _ _ => ⟨rfl,rfl⟩,
    fun _ _ => by simp,fun _ _ _ => by simp⟩

def schedule (p : Path block size last) : Schedule where
  canBlock _ := block
  clock k _ := p.clock k
  state k := alone (p.point k)
  start := by rw [p.start]; rfl
  tick := p.tick
  fair _ _ _ pending := by contradiction

private theorem liftCut {P Q : Prop} {i u v w : Nat}
    (past : P ↔ Q ∧ i < v) (future : Q → i < w)
    (bound : u ≤ v) (k n : Nat) :
    (if k ≤ n then P ∧ i < u else Q) ↔ Q ∧ i < (if k ≤ n then u else w) := by
  split
  · exact ⟨fun h => ⟨(past.mp h.1).1,h.2⟩,fun h =>
      ⟨past.mpr ⟨h.1,Nat.lt_of_lt_of_le h.2 bound⟩,h.2⟩⟩
  · exact ⟨fun h => ⟨h,future h⟩,And.left⟩

def snoc (p : Path block n s) (m : Nat) (next : State) (now : Date.Time)
    (tick : AtTick block s next now) (adv : m = n ∨ m = n + 1)
    (sync : ∀ ref, ref ∈ s.syncs ↔ ref ∈ next.syncs ∧ ref.index < n)
    (edge : ∀ x y, (x,y) ∈ s.edges ↔ (x,y) ∈ next.edges ∧ y.index < n)
    (syncBound : ∀ ref ∈ next.syncs, ref.index < m)
    (edgeBound : ∀ x y, (x,y) ∈ next.edges → y.index < m) : Path block m next where
  endTime := p.endTime + 1
  point k := if k ≤ p.endTime then p.point k else next
  pos k := if k ≤ p.endTime then p.pos k else m
  clock k := if k < p.endTime then p.clock k else now
  start := by simp [p.start]
  zero := by simp [p.zero]
  tick k := by
    rcases Nat.lt_trichotomy k p.endTime with lt | eq | gt
    · rw [ite_eq_left (Nat.le_of_lt lt),ite_eq_left (show k+1 ≤ p.endTime from lt),ite_eq_left lt]
      exact p.tick k
    · obtain ⟨atEnd,_⟩ := p.tail k (Nat.le_of_eq eq.symm)
      rw [ite_eq_left (Nat.le_of_eq eq),ite_eq_right (by omega),ite_eq_right (by omega),atEnd]
      exact tick
    · rw [ite_eq_right (Nat.not_le_of_lt gt),ite_eq_right (by omega)]
      exact .idle
  advances k := by
    rcases Nat.lt_trichotomy k p.endTime with lt | eq | gt
    · rw [ite_eq_left (show k+1 ≤ p.endTime from lt),ite_eq_left (Nat.le_of_lt lt)]
      exact p.advances k
    · rw [ite_eq_right (by omega),ite_eq_left (Nat.le_of_eq eq),(p.tail k (Nat.le_of_eq eq.symm)).2]
      exact adv
    · exact .inl (by rw [ite_eq_right (by omega),ite_eq_right (Nat.not_le_of_lt gt)])
  limit k := by split; exact Nat.le_trans (p.limit k) (by omega); exact Nat.le_refl _
  tail k h := by simp [show ¬k ≤ p.endTime by omega]
  syncs k ref := by
    rw [apply_ite (fun st : State => ref ∈ st.syncs),p.syncs]
    exact liftCut (sync ref) (syncBound ref) (p.limit k) k p.endTime
  edges k x y := by
    rw [apply_ite (fun st : State => (x,y) ∈ st.edges),p.edges]
    exact liftCut (edge x y) (edgeBound x y) (p.limit k) k p.endTime

end Path
end Ecma262.Runtime.Runner.Waiters
