module

public import Ecma262.Runtime.TypedCopy.Copy
public import Ecma262.Runtime.TypedJoin.Shape

@[expose] public section

namespace Ecma262.Runtime.TypedCopy
open ReferenceRecords TypedIndex
open ArrayMoves (clamped finishAt clamped_le finish_le)
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {h m f : Heap} {obj src dest : ObjectId}
    {recv start stop value : Value} {first last n cap : Nat}
    {w : TypedWitness} {v : TypedArraySlots} {count : Option Nat}

def observedLength (w : TypedWitness) : Nat := if w.outOfBounds then 0 else w.length

/-- The only two-argument call is made for an auto-length source with
undefined end. The explicit end is clamped against the first observation,
even if converting start or end has changed the backing buffer. -/
inductive Request (δ : Dispatch) (r : Realm) (v : TypedArraySlots)
    (stop : Value) (n first : Nat) (h : Heap) : Option Nat → Heap → Prop where
  | auto (tracking : v.arrayLength = none) (openEnd : stop = .undefined) :
      Request δ r v stop n first h none h
  | sized {m : Heap} {last : Nat} (fixed : v.arrayLength ≠ none ∨ stop ≠ .undefined)
      (read : finishAt δ r stop n h m (.ok last)) :
      Request δ r v stop n first h (some (last-first)) m

theorem Request.args (req : Request δ r v stop n first h count m) :
    ((viewArgs v first count).length = 2 ↔ v.arrayLength = none ∧ stop = .undefined) ∧
    (count.isSome → (viewArgs v first count).length = 3) ∧
    ∀ k, count = some k → k ≤ n-first := by
  cases req with
  | auto tracking openEnd => simp [viewArgs,tracking,openEnd]
  | sized fixed read =>
    have le := finish_le read
    rcases fixed with fixed|fixed <;> simp [viewArgs,fixed] <;> omega

theorem chosen : choose δ r src v first count h f (.ok value) ↔
    ∃ dest, species δ r src (viewArgs v first count) h f (.ok dest) ∧ value = .object dest := by
  simp only [choose,followed_ok,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,d,create,rfl,rfl⟩; exact ⟨d,create,rfl⟩
  · rintro ⟨d,create,rfl⟩; exact ⟨_,d,create,rfl,rfl⟩

theorem selection :
    (if v.arrayLength.isNone && stop == .undefined then choose δ r obj v first none
      else followed (finishAt δ r stop n) fun last => choose δ r obj v first (some (last-first)))
      h f (.ok value) ↔
      ∃ count m dest, Request δ r v stop n first h count m ∧
        species δ r obj (viewArgs v first count) m f (.ok dest) ∧ value = .object dest := by
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq]
  constructor
  · intro ok
    split at ok
    next pair =>
      obtain ⟨_,go,rfl⟩ := chosen.mp ok
      exact ⟨_,_,_,.auto pair.1 pair.2,go,rfl⟩
    next other =>
      obtain ⟨_,_,read,create⟩ := followed_ok.mp ok
      obtain ⟨_,go,rfl⟩ := chosen.mp create
      exact ⟨_,_,_,.sized (by by_cases t : v.arrayLength = none <;> simp_all) read,go,rfl⟩
  · rintro ⟨_,_,_,req,create,rfl⟩
    cases req with
    | auto tracking openEnd =>
      rw [ite_eq_left ⟨tracking,openEnd⟩]
      exact chosen.mpr ⟨_,create,rfl⟩
    | sized fixed read =>
      rw [ite_eq_right (by rcases fixed with a|a <;> simp [a])]
      exact followed_ok.mpr ⟨_,_,read,chosen.mpr ⟨_,create,rfl⟩⟩

theorem subarray_ok : subarray δ r recv start stop h f (.ok value) ↔
    ∃ obj v w a b first count m dest,
      recv = .object obj ∧ slots obj h h (.ok v) ∧
      witness δ obj .sc h a (.ok w) ∧
      clamped δ r start (observedLength w) a b (.ok first) ∧
      Request δ r v stop (observedLength w) first b count m ∧
      species δ r obj (viewArgs v first count) m f (.ok dest) ∧ value = .object dest := by
  rw [subarray,followed_ok]
  constructor
  · rintro ⟨_,o,recvOK,rest⟩
    cases recv <;> try cases recvOK.2
    obtain ⟨rfl,eq⟩ := recvOK
    cases eq
    obtain ⟨_,v,view,more⟩ := followed_ok.mp rest
    obtain ⟨rfl,_⟩ := slots_ok.mp view
    obtain ⟨a,w,sample,steps⟩ := followed_ok.mp more
    obtain ⟨b,i,startAt,pick⟩ := followed_ok.mp steps
    obtain ⟨c,m,d,req,go,rfl⟩ := selection.mp pick
    exact ⟨_,v,w,a,b,i,c,m,d,rfl,view,sample,startAt,req,go,rfl⟩
  · rintro ⟨o,v,w,a,b,i,c,m,d,rfl,view,sample,startAt,req,go,rfl⟩
    exact ⟨_,o,⟨rfl,rfl⟩,.inl ⟨_,_,view,.inl ⟨_,_,sample,.inl
      ⟨_,_,startAt,selection.mpr ⟨c,m,d,req,go,rfl⟩⟩⟩⟩⟩

theorem offset_inside (sample : w.cached = some cap) (valid : w.outOfBounds = false)
    (index : clamped δ r start (observedLength w) h m (.ok first)) :
    typedPosition w.view first ≤ cap := by
  have le := clamped_le index
  simp [observedLength,valid] at le
  rw [typedPosition,Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
    (TypedJoin.extent (TypedJoin.fits.mp valid) sample)

theorem invalid_offset (invalid : w.outOfBounds = true)
    (index : clamped δ r start (observedLength w) h m (.ok first)) :
    first = 0 ∧ typedPosition w.view first = w.view.byteOffset := by
  have le := clamped_le index
  simp [observedLength,invalid] at le
  simp [le,typedPosition]

/-- For the standard constructor on a resizable buffer, the default
end of a tracking view continues to use auto length after growth. A
fixed view, or a supplied end, fixes a count at the observed length. -/
theorem layout (req : Request δ r v stop n first h count m)
    (aligned : v.byteOffset % v.element.size = 0)
    (made : typedArrayLayout v.buffer v.element false cap (typedPosition v first) count = .ok target) :
    target.buffer = v.buffer ∧ target.byteOffset = typedPosition v first ∧
    target.element = v.element ∧ target.arrayLength = count ∧
    (target.arrayLength = none ↔ v.arrayLength = none ∧ stop = .undefined) := by
  have begin : typedPosition v first % v.element.size = 0 := by
    simp [typedPosition,Nat.add_mod,aligned]
  have rule := (TypedConstructors.layout_iff begin).mp made
  cases req with
  | auto tracking openEnd =>
    obtain ⟨_,rfl⟩ := rule
    exact ⟨rfl,rfl,rfl,rfl,iff_of_true rfl ⟨tracking,openEnd⟩⟩
  | sized fixed read =>
    obtain ⟨_,rfl⟩ := rule
    exact ⟨rfl,rfl,rfl,rfl,iff_of_false (by intro h; cases h)
      (by rcases fixed with a|a <;> simp [a])⟩

end Ecma262.Runtime.TypedCopy
