module

public import Ecma262.Runtime.RegExpSplitAudit.Public
public import Ecma262.Runtime.ArrayMoves.Dense
public import Ecma262.Runtime.StandardConstructors.Generic.Mutable

@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords RegExpReplaceAudit
open StandardConstructors.Array (Contents fresh)
open DestructuringAudit.Fresh (array_index newLength install)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {a obj splitter proto : ObjectId}
  {h m z : Heap} {n i j k limit : Nat} {v : Value} {c : Cell}
  {us vs : List Value} {gaps : List (Heap × Heap)} {s : JSString}

/-- Every point at which user code might run after the result array has
been allocated. These are the actual effects, including conversions. -/
inductive Other (δ : Dispatch) (r : Realm) : Heap → Heap → Prop
  | bound (ok : StringAudit.splitLimit δ r b prior later (.ok l)) : Other δ r prior later
  | set (ok : writeIndex δ o (.ofInt (t : Nat)) prior later (.ok ())) : Other δ r prior later
  | exec (ok : execute δ r o x prior later (.ok got)) : Other δ r prior later
  | length (ok : readLength δ r o propKey prior later (.ok l)) : Other δ r prior later
  | capture (ok : readKey δ o (.str name) prior later (.ok x)) : Other δ r prior later

/-- A record of all successful data writes to the increasing, zero-based
output positions, interspersed with the boundaries of the other effects.
No noninterference assumption is needed to extract this record. -/
inductive Writes (δ : Dispatch) (r : Realm) (a : ObjectId) :
    Nat → Heap → Nat → Heap → List Value → List (Heap × Heap) → Prop
  | same {i h : _} : Writes δ r a i h i h [] []
  | gap {i h z : _} (other : Other δ r h z) : Writes δ r a i h i z [] [(h,z)]
  | put {i h z v : _} (write : push δ a i v h z (.ok ())) : Writes δ r a i h (i+1) z [v] []
  | thenDo {i h j m k z xs ys bs cs : _} (left : Writes δ r a i h j m xs bs)
      (right : Writes δ r a j m k z ys cs) : Writes δ r a i h k z (xs ++ ys) (bs ++ cs)

theorem Writes.size (log : Writes δ r a i h j z vs gaps) : i + vs.length = j := by
  induction log with
  | same | gap | put => rfl
  | thenDo left right il ir => rw [List.length_append,←Nat.add_assoc,il,ir]

def Kept (a : ObjectId) (gaps : List (Heap × Heap)) : Prop :=
  ∀ x ∈ gaps, x.2.objects a = x.1.objects a

theorem push_iff (arrays : TemplateAudit.Arrays δ) (live : h.objects a = some c)
    (state : Contents proto i us c) {out : Outcome Unit} :
    push δ a i v h z out ↔ ∃ name, Number.ToString (.ofInt i) decimal name ∧
      z = h.set a (install c i i (.str name) v) ∧ out = .ok () := by
  simp only [push,ArraySplice.act,ArrayMoves.rendered]
  apply exists_congr; intro name
  apply and_congr_right; intro fmt
  rw [←ArrayMoves.check_eq,run]
  exact state.ready.definition arrays live fmt v _ _

/-- For gaps that preserve the private result array, there is no hole or
extra own key, even for undefined captures. This concerns only the gaps of
the given witness, not arbitrary dispatches on arbitrary unrelated heaps. -/
theorem Writes.dense (log : Writes δ r a i h j z vs gaps)
    (arrays : TemplateAudit.Arrays δ) (kept : Kept a gaps)
    (live : h.objects a = some c) (state : Contents proto i us c)
    (pos : us.length = i) (small : j < 2^32) :
    ∃ b, z.objects a = some b ∧ Contents proto j (us ++ vs) b := by
  induction log generalizing us c with
  | same => exact ⟨_,live,by rwa [List.append_nil]⟩
  | gap other =>
    exact ⟨_,(kept _ (List.mem_singleton_self _)).trans live,by rwa [List.append_nil]⟩
  | @put i h z v write =>
    subst i
    have lt : us.length < 2^32-1 := by omega
    obtain ⟨name,fmt,rfl,_⟩ := (push_iff arrays live state).mp write
    have next := state.add v ((array_index fmt).mpr ⟨rfl,lt⟩) fmt
    rw [newLength,ite_eq_left lt,Nat.max_eq_right (by omega)] at next
    exact ⟨_,Heap.get_set ..,next⟩
  | thenDo left right il ir =>
    have more := right.size
    obtain ⟨_,seen,first⟩ := il (fun x mem => kept x (List.mem_append_left _ mem))
      live state pos (by omega)
    rw [←List.append_assoc]
    exact ir (fun x mem => kept x (List.mem_append_right _ mem)) seen first
      (by rw [List.length_append,pos,left.size]) small

def Log (δ : Dispatch) (r : Realm) (a : ObjectId) (i : Nat) (h : Heap) (j : Nat) (z : Heap) :=
  ∃ vs gaps, Writes δ r a i h j z vs gaps

theorem Log.same : Log δ r a i h i h := ⟨_,_,.same⟩
theorem Log.put (ran : push δ a i v h z (.ok ())) : Log δ r a i h (i+1) z :=
  ⟨_,_,.put ran⟩
theorem Log.gap (other : Other δ r h z) : Log δ r a i h i z := ⟨_,_,.gap other⟩
theorem Log.thenDo (left : Log δ r a i h j m) (right : Log δ r a j m k z) :
    Log δ r a i h k z := by
  obtain ⟨_,_,l⟩ := left
  obtain ⟨_,_,r⟩ := right
  exact ⟨_,_,.thenDo l r⟩

theorem copy_log (ok : copy δ obj a i j n h z (.ok k)) : Log δ r a j h k z := by
  induction n generalizing i j h with
  | zero => obtain ⟨rfl,eq⟩ := ok; cases eq; exact .same
  | succ n ih =>
    obtain ⟨_,⟨⟩,op,rest⟩ := followed_ok.mp ok
    obtain ⟨_,_,wrote⟩ := ArrayMoves.rendered.mp op
    obtain ⟨_,_,read,write⟩ := followed_ok.mp wrote
    exact .thenDo (.gap (.capture read)) (.thenDo (.put write) (ih rest))

end Ecma262.Runtime.RegExpSplitAudit
