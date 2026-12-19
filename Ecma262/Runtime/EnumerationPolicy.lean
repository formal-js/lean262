module

public import Ecma262.Runtime.EnumerationAudit.Plan

@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- The part of a cell needed to establish whether CreateForInIterator's
order is mandatory. No Proxy trap is consulted to build this view. -/
structure View where
  base : Ordinary
  exceptional : Bool

/-- An exempt object ends the check immediately. Otherwise the prefix
has to extend all the way to null, including the starting object. -/
inductive Chain (lookup : ObjectId → Option View) :
    Option ObjectId → Option (List ObjectId) → Prop where
  | root : Chain lookup none (some [])
  | exempt (found : lookup o = some v) (special : v.exceptional = true) :
      Chain lookup (some o) none
  | link (found : lookup o = some v) (ordinary : v.exceptional = false)
      (tail : Chain lookup v.base.prototype path) :
      Chain lookup (some o) (path.map (o :: ·))

inductive Guard where
  | varying
  | watch (root : ObjectId) (ancestors : List ObjectId)
  deriving DecidableEq

def Initial (lookup : ObjectId → Option View) (root : ObjectId) : Guard → Prop
  | .varying => Chain lookup (some root) none
  | .watch o ancestors => o = root ∧ Chain lookup (some root) (some (root :: ancestors))

theorem Chain.unique {lookup : ObjectId → Option View} {start path other}
    (p : Chain lookup start path) (q : Chain lookup start other) : path = other := by
  induction p generalizing other with
  | root => cases q; rfl
  | exempt found special =>
    cases q with
    | exempt => rfl
    | link found' ordinary =>
      rw [found] at found'
      cases found'
      rw [special] at ordinary
      contradiction
  | link found ordinary _ ih =>
    cases q with
    | exempt found' special =>
      rw [found] at found'
      cases found'
      rw [special] at ordinary
      contradiction
    | link found' _ tail =>
      rw [found] at found'
      cases found'
      rw [ih tail]

theorem Initial.unique {lookup : ObjectId → Option View} {root a b}
    (p : Initial lookup root a) (q : Initial lookup root b) : a = b := by
  cases a <;> cases b
  · rfl
  · have bad := Chain.unique p q.2
    contradiction
  · have bad := Chain.unique p.2 q
    contradiction
  · have eq := Chain.unique p.2 q.2
    simp only [Option.some.injEq,List.cons.injEq] at eq
    rw [p.1,q.1,eq.2]

/-- Compare every property, including symbol and non-enumerable keys.
An addition on the receiver alone is not a reason to depart from the
reference algorithm. A value, writable or configurable change alone
does not invalidate its order either. -/
def changed (ancestor : Bool) (old new : Ordinary) : Bool :=
  old.prototype != new.prototype ||
  old.order.any (fun k => (old.own k).map Property.enumerable !=
    (new.own k).map Property.enumerable) ||
  (ancestor && new.order.any (fun k => (old.own k).isNone))

theorem changed_iff (ancestor : Bool) (old new : Ordinary) :
    changed ancestor old new = true ↔
      old.prototype ≠ new.prototype ∨
      (∃ k, (old.own k).isSome = true ∧
        (old.own k).map Property.enumerable ≠ (new.own k).map Property.enumerable) ∨
      (ancestor = true ∧ ∃ k, (new.own k).isSome = true ∧ old.own k = none) := by
  simp [changed,List.any_eq_true,old.domain,new.domain,or_assoc]

/-- Once any watched prototype link changes, there is no need to
recompute the chain. The reference constraint has already expired.
Apply at each write, including writes undone before the next call. -/
def Guard.write (guard : Guard) (o : ObjectId) (old new : Ordinary) : Guard :=
  match guard with
  | .varying => .varying
  | .watch target ancestors =>
    let ancestor := ancestors.contains o
    if (o == target || ancestor) && changed ancestor old new then .varying else guard

theorem Guard.irreversible (o : ObjectId) (old new : Ordinary) :
    Guard.varying.write o old new = .varying := rfl

theorem Guard.unrelated (root o : ObjectId) (ancestors : List ObjectId) (old new : Ordinary)
    (other : o ≠ root) (outside : o ∉ ancestors) :
    (Guard.watch root ancestors).write o old new = .watch root ancestors := by
  simp [Guard.write,other,outside]

/-- An implementation chooses only the order, never the elements of a
snapshot. Thus there is no policy that fabricates a key or discards an
unprocessed key. Only string keys enter the schedule. -/
structure Reordering (keys : List JSString) where
  names : List JSString
  permutation : names.Perm keys

structure Cursor where
  object : ObjectId
  visited : List JSString
  remaining : List JSString

structure Policy where
  /-- A buffered proposal supersedes the immediate scheduling choices below. -/
  plan : Option Plan := none
  order : (cursor : Cursor) → (keys : List JSString) → Reordering keys :=
    fun _ keys => ⟨keys,.refl _⟩
  refresh : Cursor → Bool := fun _ => false
  includeNew : Cursor → JSString → Bool := fun _ _ => false

/-- An optional refresh can contribute only names discovered by a new
OwnPropertyKeys invocation. Neither processed nor pending names can
be added to the work list a second time. -/
def Policy.additions (p : Policy) (c : Cursor) (keys : List JSString) :=
  keys.filter fun k => !c.visited.contains k && !c.remaining.contains k && p.includeNew c k

def Policy.resume (p : Policy) (c : Cursor) (keys : List JSString) : List JSString :=
  (p.order c (c.remaining ++ p.additions c keys)).names

theorem Policy.resume_iff (p : Policy) (c : Cursor) (keys : List JSString) (k : JSString) :
    k ∈ p.resume c keys ↔ k ∈ c.remaining ∨
      (k ∈ keys ∧ k ∉ c.visited ∧ k ∉ c.remaining ∧ p.includeNew c k = true) := by
  unfold resume
  rw [Reordering.permutation _ |>.mem_iff]
  simp [additions,and_assoc]

theorem Policy.no_refresh (p : Policy) (c : Cursor) : (p.resume c []).Perm c.remaining := by
  unfold resume
  exact (p.order c _).permutation.trans (by simp [additions])

def reversed : Policy where
  order := fun _ keys => ⟨keys.reverse,List.reverse_perm _⟩

def discover : Policy where
  refresh := fun _ => true
  includeNew := fun _ _ => true

theorem Guard.write_self (g : Guard) (id : ObjectId) (b : Ordinary) : g.write id b b = g := by
  have same (a : Bool) : changed a b b = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have := (changed_iff a b b).mp bad
    simp at this
    obtain ⟨_,k,someKey,absent⟩ := this
    rw [absent] at someKey; contradiction
  cases g <;> simp [Guard.write,same]

end Ecma262.Runtime.Enumeration
