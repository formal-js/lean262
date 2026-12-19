module


@[expose] public section

namespace Ecma262.Memory
abbrev Bytes := List (Fin 256)
abbrev Rel (E : Type) := E → E → Prop

structure Region where
  block : Nat
  start : Nat
  size : Nat

def Region.contains (r : Region) (i : Nat) := r.start ≤ i ∧ i < r.start + r.size
def Region.overlap (a b : Region) :=
  a.block = b.block ∧ a ≠ b ∧ ∃ i, a.contains i ∧ b.contains i

inductive Order where | init | unordered | sc
inductive Event where
  | read (range : Region) (atomic noTear : Bool)
  | write (range : Region) (order : Order) (noTear : Bool) (payload : Bytes)
  | rmw (range : Region) (payload : Bytes) (modify : Bytes → Bytes → Bytes)
  | synchronize
  | host

def Event.region : Event → Option Region
  | .read r .. | .write r .. | .rmw r .. => some r
  | _ => none
def Event.reads : Event → Prop | .read .. | .rmw .. => True | _ => False
def Event.writes : Event → Prop | .write .. | .rmw .. => True | _ => False
def Event.sc : Event → Prop
  | .read _ true _ | .write _ .sc .. | .rmw .. => True
  | _ => False
def Event.init : Event → Prop | .write _ .init .. => True | _ => False
def Event.noTear : Event → Prop
  | .read _ _ true | .write _ _ true _ | .rmw .. => True
  | _ => False

/-- E indexes event occurrences, so identical records can be distinct events.
Each agent's list is represented by its initial segment of natural positions.
An unbounded segment also admits the infinite executions in the liveness rule. -/
structure Execution (E : Type) where
  event : E → Event
  agent : E → Nat
  index : E → Nat
  unique : ∀ a b, agent a = agent b → index a = index b → a = b
  initial : ∀ a i, i < index a → ∃ b, agent b = agent a ∧ index b = i
  agentSync : Rel E
  syncTypes : ∀ a b, agentSync a b → event a = .synchronize ∧ event b = .synchronize
  hostSync : Rel E
  sources : E → List E
  chosen : E → Bytes

def StrictPartial (r : Rel E) : Prop :=
  (∀ x, ¬r x x) ∧ ∀ x y z, r x y → r y z → r x z
def StrictTotal (r : Rel E) : Prop :=
  StrictPartial r ∧ ∀ x y, x ≠ y → r x y ∨ r y x

inductive Path (r : Rel E) : Rel E
  | edge (h : r a b) : Path r a b
  | trans (ab : Path r a b) (bc : Path r b c) : Path r a c

namespace Execution
variable {E : Type} (x : Execution E)
def shared (a : E) := (x.event a).region.isSome = true
def hostSet (a : E) := ¬x.shared a
def equalRange (a b : E) :=
  ∃ r, (x.event a).region = some r ∧ (x.event b).region = some r
def overlapping (a b : E) :=
  ∃ r s, (x.event a).region = some r ∧ (x.event b).region = some s ∧ r.overlap s
def agentOrder (a b : E) := x.agent a = x.agent b ∧ x.index a < x.index b
def validHost : Prop :=
  StrictPartial x.hostSync ∧
  (∀ a b, x.hostSync a b → x.hostSet a ∧ x.hostSet b) ∧
  ∀ a, ¬ Path (fun b c => x.hostSync b c ∨ x.agentOrder b c) a a

def validSources : Prop :=
  ∀ a r, (x.event a).reads → (x.event a).region = some r →
    (x.sources a).length = r.size ∧ a ∉ x.sources a ∧
    ∀ i b, (x.sources a)[i]? = some b → (x.event b).writes ∧
      ∃ s, (x.event b).region = some s ∧ s.contains (r.start + i)

/-- Only reads have a list of contributing writes. -/
def readsFrom (a b : E) := (x.event a).reads ∧ b ∈ x.sources a ∧ x.shared b

def synchronizes (a b : E) :=
  (x.readsFrom b a ∧ (x.event b).sc ∧ (x.event a).sc ∧ x.equalRange b a) ∨
  x.agentSync a b ∨ x.hostSync a b

def edge (a b : E) :=
  x.agentOrder a b ∨ x.synchronizes a b ∨ ((x.event a).init ∧ x.overlapping a b)
def hb := Path x.edge

/-- Recursive composition follows actual writes, including the read part
of RMW. Finite evidence cannot justify a self-supporting cycle. -/
inductive Compose : Nat → List E → Bytes → Prop
  | nil : Compose i [] []
  | write (hw : x.event w = .write r order tear bytes)
      (atByte : bytes[i - r.start]? = some b)
      (rest : Compose (i+1) ws bs) : Compose i (w :: ws) (b :: bs)
  | rmw (hw : x.event w = .rmw r payload f)
      (read : Compose r.start (x.sources w) old)
      (atByte : (f old payload)[i - r.start]? = some b)
      (rest : Compose (i+1) ws bs) : Compose i (w :: ws) (b :: bs)

def valueOfRead (a : E) (bytes : Bytes) :=
  (x.event a).reads ∧ ∃ r, (x.event a).region = some r ∧ x.Compose r.start (x.sources a) bytes

def validChosen := ∀ a, (x.event a).reads → x.valueOfRead a (x.chosen a)

def coherent := ∀ a r i w, (x.event a).reads → (x.event a).region = some r →
  (x.sources a)[i]? = some w → ¬ x.hb a w ∧
  ¬ ∃ v s, (x.event v).writes ∧ (x.event v).region = some s ∧ s.contains (r.start + i) ∧
    x.hb w v ∧ x.hb v a

def tearFree := ∀ a w v, (x.event a).noTear → x.readsFrom a w → (x.event w).noTear →
  x.equalRange a w → x.equalRange v w → (x.event v).noTear → x.readsFrom a v → w = v

def memoryOrder (mo : Rel E) :=
  StrictTotal mo ∧ (∀ a b, x.hb a b → mo a b) ∧
  (∀ a w, x.readsFrom a w →
    ¬ ∃ v, (x.event v).writes ∧ (x.event v).sc ∧ mo w v ∧ mo v a ∧
      ((x.synchronizes w a ∧ x.equalRange v a) ∨
       (x.hb w a ∧ x.hb v a ∧ (x.event w).sc ∧ x.equalRange w v) ∨
       (x.hb w a ∧ x.hb w v ∧ (x.event a).sc ∧ x.equalRange v a))) ∧
  (∀ w, (x.event w).writes → (x.event w).sc →
    ∃ prior : List E, ∀ a, (x.event a).reads → x.equalRange a w → mo a w → a ∈ prior)

structure Valid : Prop where
  sourcesOk : x.validSources
  hostOk : x.validHost
  order : StrictPartial x.hb
  chosenOk : x.validChosen
  coherence : x.coherent
  tear : x.tearFree
  sequential : ∃ mo, x.memoryOrder mo

/-- The draft uses the negation of a conjunction of both directions here. -/
def race (a b : E) :=
  x.shared a ∧ x.shared b ∧ a ≠ b ∧ ¬(x.hb a b ∧ x.hb b a) ∧
    (((x.event a).writes ∧ (x.event b).writes ∧ (x.equalRange a b ∨ x.overlapping a b)) ∨
      x.readsFrom a b ∨ x.readsFrom b a)

def dataRace (a b : E) :=
  x.race a b ∧ (¬(x.event a).sc ∨ ¬(x.event b).sc ∨ x.overlapping a b)
def raceFree := ∀ a b, ¬x.dataRace a b

theorem compose_length (h : x.Compose i ws bs) : bs.length = ws.length := by
  induction h <;> simp_all

theorem chosen_size (h : x.Valid) (a : E) (r : Region) (ha : (x.event a).reads)
    (hr : (x.event a).region = some r) : (x.chosen a).length = r.size := by
  obtain ⟨_,s,hs,hc⟩ := h.chosenOk a ha
  exact (x.compose_length hc).trans (h.sourcesOk a r ha hr).1

theorem sc_visibility (h : x.Valid) (r w : E) (reads : x.readsFrom r w)
    (ar : (x.event r).sc) (aw : (x.event w).sc) (eq : x.equalRange r w) :
    x.hb w r ∧ ¬x.hb r w := by
  have before : x.hb w r := .edge (.inr (.inl (.inl ⟨reads,ar,aw,eq⟩)))
  exact ⟨before, fun after => h.order.1 w (.trans before after)⟩

theorem sc_no_intervening (mo : Rel E) (ok : x.memoryOrder mo) (r w v : E)
    (reads : x.readsFrom r w) (sw : x.synchronizes w r)
    (wv : (x.event v).writes) (av : (x.event v).sc) (eq : x.equalRange v r) :
    ¬ (mo w v ∧ mo v r) := by
  rintro ⟨h₁,h₂⟩
  exact ok.2.2.1 r w reads ⟨v,wv,av,h₁,h₂,.inl ⟨sw,eq⟩⟩
end Execution
end Ecma262.Memory
