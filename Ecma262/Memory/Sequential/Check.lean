module

public import Ecma262.Memory.Composition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} (x : Execution (Fin n))

/-- All events belong to one agent, indexed in their actual log order.
There is no inter-agent communication in this check. -/
structure Local : Prop where
  agent : ∀ a b, x.agent a = x.agent b
  index : ∀ a, x.index a = a.val
  agentSync : ∀ a b, ¬x.agentSync a b
  hostSync : ∀ a b, ¬x.hostSync a b

private instance : DecidableEq Region := by
  intro r s
  if eq : r.block = s.block ∧ r.start = s.start ∧ r.size = s.size then
    exact isTrue (by cases r; cases s; exact Region.mk.injEq .. ▸ eq)
  else exact isFalse (by rintro rfl; exact eq ⟨rfl,rfl,rfl⟩)

private instance (e : Event) : Decidable e.reads := by
  cases e <;> first | exact isFalse id | exact isTrue trivial
private instance (e : Event) : Decidable e.writes := by
  cases e <;> first | exact isFalse id | exact isTrue trivial
private instance (e : Event) : Decidable e.init := by
  cases e <;> try (first | exact isFalse id | exact isTrue trivial)
  case write o _ _ => cases o <;> first | exact isFalse id | exact isTrue trivial
private instance (e : Event) : Decidable e.noTear := by
  cases e <;> try (first | exact isFalse id | exact isTrue trivial)
  case write flag _ => cases flag <;> first | exact isFalse id | exact isTrue trivial
  case read flag => cases flag <;> first | exact isFalse id | exact isTrue trivial

def covers (e : Event) (loc : Nat) :=
  match e.region with
  | none => False
  | some r => r.contains loc

instance (e : Event) (i : Nat) : Decidable (covers e i) := by
  unfold covers
  cases e.region with
  | none => exact isFalse id
  | some r => exact inferInstanceAs (Decidable (r.start ≤ i ∧ i < r.start + r.size))

def crossing (e f : Event) :=
  match e.region, f.region with
  | some r, some s =>
    r.block = s.block ∧ r ≠ s ∧
      max r.start s.start < min (r.start + r.size) (s.start + s.size)
  | _, _ => False

instance (e f : Event) : Decidable (crossing e f) := by
  unfold crossing
  cases e.region <;> cases f.region <;> infer_instance

def start (e : Event) : Region := e.region.getD ⟨0,0,0⟩

/-- Check the precise byte address, contributor, payload and intervening
writes. The source selection procedure is independent of these checks. -/
def Byte (a : Fin n) (i : Nat) (w : Fin n) (b : Fin 256) : Prop :=
  w < a ∧ (x.event w).writes ∧ covers (x.event w) i ∧
    x.atAddress w i = some b ∧
    ∀ v : Fin n, w < v → v < a → (x.event v).writes → ¬covers (x.event v) i

instance (a i w b) : Decidable (Byte x a i w b) := by unfold Byte; infer_instance

def BytesOk (a : Fin n) : Nat → List (Fin n) → Bytes → Prop
  | _, [], [] => True
  | i, w::ws, b::bs => Byte x a i w b ∧ BytesOk a (i+1) ws bs
  | _, _, _ => False

instance bytesDec (a : Fin n) (i : Nat) (ws : List (Fin n)) (bs : Bytes) :
    Decidable (BytesOk x a i ws bs) :=
  match ws,bs with
  | [],[] => isTrue trivial
  | [],_::_ | _::_,[] => isFalse id
  | w::ws,b::bs =>
    let _ := bytesDec a (i+1) ws bs
    inferInstanceAs (Decidable (Byte x a i w b ∧ BytesOk x a (i+1) ws bs))

def Aligned (a w : Fin n) : Prop :=
  (x.event w).noTear ∧ (x.event w).region = (x.event a).region

instance (a w) : Decidable (Aligned x a w) := by unfold Aligned; infer_instance

def Read (a : Fin n) :=
  (x.sources a).length = (start (x.event a)).size ∧
    BytesOk x a (start (x.event a)).start (x.sources a) (x.chosen a) ∧
    ((x.event a).noTear → ∀ w ∈ x.sources a, Aligned x a w →
      ∀ v ∈ x.sources a, Aligned x a v → w = v)

instance (a) : Decidable (Read x a) := by unfold Read; infer_instance

def Check : Prop :=
  (∀ a, (x.event a).init → ∀ b, crossing (x.event a) (x.event b) → a < b) ∧
  (∀ a, (x.event a).reads → Read x a)

instance : Decidable (Check x) := by unfold Check; infer_instance

end Ecma262.Memory.Sequential
