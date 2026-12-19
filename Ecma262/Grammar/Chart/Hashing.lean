module

public import Ecma262.Grammar.Chart
public import Std.Data.DHashMap.Basic
import Std.Data.DHashMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Hashing
open Std

/-- Reference search parameterized by the hash function. In particular
the old length hash and even a single bucket are allowed. Duplicate
detection scans the answers and compares their remaining lengths. -/
structure Reference (c : Config) (h : Hashable Query) where
  table : @DHashMap Query (Bucket c) _ h
  pending : List (Action c)

variable {c : Config} {h : Hashable Query}

def step (t : @DHashMap Query (Bucket c) _ h) (todo : List (Action c)) :
    Action c → Reference c h
  | .ask q k =>
    match t.get? q with
    | none => ⟨t.insert q {Bucket.empty with waiting := [k]},expand c q ++ todo⟩
    | some b => ⟨t.insert q {b with waiting := k :: b.waiting},b.answers.flatMap k ++ todo⟩
  | .reply q a =>
    let b := (t.get? q).getD Bucket.empty
    if b.answers.any (fun prev => prev.rest.length == a.rest.length) then
      ⟨t,todo⟩
    else
      ⟨t.insert q (b.add a),b.waiting.flatMap (fun k => k a) ++ todo⟩

def search : Nat → Reference c h → Except Miss (Reference c h)
  | _, ⟨t,[]⟩ => .ok ⟨t,[]⟩
  | 0, _ => .error .exhausted
  | n+1, ⟨t,a::todo⟩ => search n (step t todo a)

def Equal (a : State c) (b : Reference c h) :=
  a.pending = b.pending ∧ ∀ k, a.table.get? k = b.table.get? k

def Same : Except Miss (State c) → Except Miss (Reference c h) → Prop
  | .ok a, .ok b => Equal a b
  | .error e, .error f => e = f
  | _, _ => False

private theorem one (s : @DHashMap Query (Bucket c) _ instHashableQuery) (t : @DHashMap Query (Bucket c) _ h)
    (todo : List (Action c)) (a : Action c) (eq : ∀ k, s.get? k = t.get? k) :
    Equal (advance c s todo a) (step t todo a) := by
  cases a with
  | ask q k =>
    simp only [advance,step,eq]
    cases t.get? q <;> exact ⟨rfl,fun x => by simp only [DHashMap.get?_insert,eq]⟩
  | reply q a =>
    simp only [advance,step,Bucket.seen,eq]
    split
    · exact ⟨rfl,eq⟩
    · exact ⟨rfl,fun x => by simp only [DHashMap.get?_insert,eq]⟩

/-- Pointwise equality includes the order and trees of every answer,
all waiting continuations and every remaining work item at every fuel. -/
theorem fill_eq (fuel : Nat) (a : State c) (b : Reference c h) (eq : Equal a b) :
    Same (fill c fuel a) (search fuel b) := by
  induction fuel generalizing a b with
  | zero =>
    rcases a with ⟨s,todo⟩
    rcases b with ⟨t,more⟩
    obtain ⟨rfl,agree⟩ := eq
    cases todo
    · exact ⟨rfl,agree⟩
    · exact rfl
  | succ n ih =>
    rcases a with ⟨s,todo⟩
    rcases b with ⟨t,more⟩
    obtain ⟨rfl,agree⟩ := eq
    cases todo with
    | nil => exact ⟨rfl,agree⟩
    | cons job pending => exact ih _ _ (one s t pending job agree)

theorem all_hashes (c : Config) (fuel : Nat) (jobs : List (Action c)) (h : Hashable Query) :
    Same (fill c fuel {pending := jobs}) (search (h := h) fuel ⟨∅,jobs⟩) :=
  fill_eq _ _ _ ⟨rfl, fun _ => by simp⟩

end Ecma262.Grammar.Chart.Hashing
