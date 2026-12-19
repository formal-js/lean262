module

public import Ecma262.Runtime.InvariantAudit.Sound

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

structure Records (s : History) (a : Ordinary) : Prop where
  closed : s.closed = true → a.extensible = false
  prototype : ∀ t, s.prototype = some t → a.extensible = false ∧ a.prototype = t
  missing : ∀ k, s.excluded k = true → a.extensible = false ∧ a.own k = none
  stable : ∀ k p, (k,p) ∈ s.stable → p.configurable = false ∧
    ∃ q, a.own k = some q ∧ Descriptor.allowed p q = true

theorem empty (a : Ordinary) : Records {} a := by
  constructor <;> simp

variable {s : History} {m : Method α} {x : α}

theorem Records.move (rec : Records s a) (forward : Preserves a b) : Records s b := by
  refine ⟨fun h => (forward.closed (rec.closed h)).1,?_,?_,?_⟩
  · intro t f
    obtain ⟨closed,p⟩ := rec.prototype _ f
    obtain ⟨n,g,_⟩ := forward.closed closed
    exact ⟨n,g.trans p⟩
  · intro j f
    obtain ⟨closed,p⟩ := rec.missing _ f
    obtain ⟨n,_,g⟩ := forward.closed closed
    exact ⟨n,g _ p⟩
  intro j p f
  obtain ⟨locked,q,live,allow⟩ := rec.stable _ _ f
  have fixed : q.configurable = false := by
    simp [Descriptor.allowed,locked] at allow
    exact allow.1.1
  obtain ⟨v,found,next⟩ := forward.retained j q live fixed
  exact ⟨locked,v,found,allowed_trans _ _ _ allow next⟩

theorem Records.close (rec : Records s a) (closed : a.extensible = false) :
    Records {s with closed := true} a :=
  ⟨fun _ => closed,rec.prototype,rec.missing,rec.stable⟩

theorem Records.observe (rec : Records s a) (found : a.own k = some p) :
    Records (s.learn (.own k) (some p)) a := by
  simp only [History.learn]
  split
  · exact rec
  next lock =>
    refine ⟨rec.closed,rec.prototype,rec.missing,?_⟩
    intro j q mem
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|old
    · exact ⟨by simpa using lock,_,found,allowed_self _⟩
    exact rec.stable _ _ old

theorem Records.exclude (rec : Records s a) (miss : a.own k = none) :
    Records (s.learn (.own k) none) a := by
  simp only [History.learn]
  split
  next closed =>
    refine ⟨rec.closed,rec.prototype,?_,rec.stable⟩
    intro j added
    simp only [Bool.or_eq_true,beq_iff_eq] at added
    rcases added with rfl|old
    · exact ⟨rec.closed closed,miss⟩
    exact rec.missing _ old
  exact rec

theorem Records.keys (rec : Records s a) :
    Records (s.learn .ownKeys a.ownPropertyKeys) a := by
  simp only [History.learn]
  split
  next closed =>
    refine ⟨rec.closed,rec.prototype,?_,rec.stable⟩
    intro j added
    simp only [Bool.or_eq_true,Bool.not_eq_true'] at added
    rcases added with miss|old
    · refine ⟨rec.closed closed,?_⟩
      apply Option.eq_none_of_isNone
      cases eq : a.own j
      · rfl
      have mem := (ordinaryKeysDomain a j).mpr (by rw [eq];rfl)
      simp [mem] at miss
    exact rec.missing _ old
  exact rec

theorem Records.learn {u : Cell} (rec : Records s c.base) (answer : Answer h h' o c m x)
    (found : h.objects o = some c) (next : h'.objects o = some u)
    (pres : Preserves c.base u.base) : Records (s.learn m x) u.base := by
  cases m <;> first | exact rec.move pres | skip
  case getProto =>
    obtain ⟨rfl,rfl⟩ := answer
    rw [found] at next
    cases next
    simp only [History.learn]
    split
    next closed => exact ⟨rec.closed,fun _ e => ⟨rec.closed closed,Option.some.inj e⟩,rec.missing,rec.stable⟩
    exact rec
  case extensible =>
    obtain ⟨rfl,rfl⟩ := answer
    rw [found] at next
    cases next
    cases e : c.base.extensible
    · exact rec.close e
    exact rec
  case prevent =>
    obtain ⟨rfl,t,live,closed⟩ := answer
    rw [next] at live
    cases live
    exact (rec.move pres).close closed
  case own k =>
    obtain ⟨rfl,rfl⟩ := answer
    rw [found] at next
    cases next
    cases e : c.base.own k
    · exact rec.exclude e
    exact rec.observe e
  case ownKeys =>
    obtain ⟨rfl,rfl⟩ := answer
    rw [found] at next
    cases next
    exact rec.keys

def Tracked (P : ObjectId → Prop) (seen : Ledger) (h : Heap) := ∀ o, seen o = {} ∨
  P o ∧ ∃ c, h.objects o = some c ∧ Records (seen o) c.base

variable {seen : Ledger}

theorem Tracked.live (ledger : Tracked P seen h) (found : h.objects o = some c) :
    Records (seen o) c.base := by
  rcases ledger o with init|⟨_,t,f,rec⟩
  · rw [init];exact empty _
  rw [found] at f
  cases f
  exact rec

theorem Tracked.closed (ledger : Tracked P seen h) (old : (seen o).closed = true) : P o := by
  rcases ledger o with init|⟨inside,_⟩
  · rw [init] at old;contradiction
  exact inside

theorem Tracked.advance (inside : P o) (ledger : Tracked P seen h) (found : h.objects o = some c)
    (move : Change P h h') (answer : Answer h h' o c m x) :
    Tracked P (Invariants.advance seen (normal o m x)) h' := by
  intro t
  by_cases e : t = o
  · subst t
    obtain ⟨u,live,pres⟩ := move.objects _ _ found
    refine .inr ⟨inside,_,live,?_⟩
    simp only [normal,Invariants.advance,↓reduceIte]
    exact (ledger.live found).learn answer found live pres
  rw [normal,skip_other _ _ _ e]
  rcases ledger t with init|⟨region,u,f,rec⟩
  · exact .inl init
  obtain ⟨v,next,pres⟩ := move.objects _ _ f
  exact .inr ⟨region,_,next,rec.move pres⟩

end Ecma262.Runtime.InvariantAudit
