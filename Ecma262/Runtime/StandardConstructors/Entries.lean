module

public import Ecma262.Runtime.StandardConstructors.Inheritance
public import Ecma262.Runtime.ArrayLiteralAudit.Boundaries

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

open TemplateAudit (Arrays Exact)
open ArrayInstances
open DestructuringAudit.Fresh (Ready install data lengthAfter newLength)
open ArrayLiteralAudit (extended)
set_option exponentiation.threshold 2200

namespace Array
variable {c : Cell} {n i : Nat} {vs : List Value}

/-- Non-index properties other than length are absent. All installed
entries are writable, enumerable and configurable. For a length-only
construction the list is empty even though the length may be positive. -/
structure Contents (proto : ObjectId) (n : Nat) (vs : List Value) (c : Cell) : Prop where
  ready : Ready c n
  parent : c.base.prototype = some proto
  entries : ∀ k j, Ordinary.arrayIndex k = some j → c.base.own k = vs[j]?.map data
  other : ∀ k, k ≠ lengthKey → Ordinary.arrayIndex k = none → c.base.own k = none

theorem fresh (r : Realm) (proto : ObjectId) (small : n < 2^32) :
    Contents proto n [] (initial r n (some proto)) := by
  obtain ⟨valid,parent,ext,_,len,none⟩ := initial_properties r (some proto) small
  refine ⟨⟨valid,shape_at valid ⟨small,len⟩,ext,?_⟩,parent,?_,fun k ne _ => none k ne⟩
  · intro k p ne found
    rw [none _ ne] at found
    contradiction
  · intro k j idx;simpa using none k (ArrayInstances.not_length idx)

theorem Contents.add {s : JSString} (state : Contents proto n vs c) (v : Value)
    (idx : Ordinary.arrayIndex (.str s) = some vs.length)
    (render : Number.ToString (Number.ofInt vs.length) decimal s) :
    Contents proto (newLength n vs.length) (vs ++ [v])
      (install c n vs.length (.str s) v) := by
  have next := state.ready.install render v
  refine ⟨next.ready,next.proto.trans state.parent,?_,?_⟩
  · intro k j index
    by_cases eq : j = vs.length
    · subst j
      cases index_unique index idx
      simpa using next.written
    have diff : k ≠ .str s := by rintro rfl; rw [idx] at index; cases index; contradiction
    rw [next.kept _ diff (ArrayInstances.not_length index),state.entries _ _ index]
    by_cases below : j < vs.length
    · rw [List.getElem?_append_left below]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp;omega)]
  · intro k ne other
    have diff : k ≠ .str s := by rintro rfl;rw [idx] at other; contradiction
    rw [next.kept _ diff ne,state.other _ ne other]

def fill (o : ObjectId) (i : Nat) (rest : List Value) : Program ObjectId := do
  for (v,k) in rest.zipIdx i do createDataPropertyOrThrow o (← indexKey k) v
  return o

theorem fill_cons (o : ObjectId) (i : Nat) (v : Value) (rest : List Value) :
    fill o i (v :: rest) = Program.bind (indexKey i) fun key =>
      Program.bind (createDataPropertyOrThrow o key v) fun _ => fill o (i+1) rest := by
  simp only [fill,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem filled (arrays : Arrays δ) (live : h.objects o = some c)
    (state : Contents proto n vs c) (rest : List Value) (bound : vs.length + rest.length ≤ n) :
    ∃ last cell, Exact δ h (fill o vs.length rest) last o ∧ last.objects o = some cell ∧
      Contents proto n (vs ++ rest) cell := by
  induction rest generalizing h vs c with
  | nil =>
    rw [List.append_nil]
    exact ⟨_,_,Exact.done _ _ _,live,state⟩
  | cons v rest ih =>
    have small := state.ready.shape.bound
    rw [List.length_cons] at bound
    have lt : vs.length < 2^32 - 1 := by omega
    obtain ⟨key,idx,render⟩ := TemplateAudit.key_at δ h lt
    obtain ⟨_,s,format,eq⟩ := (DestructuringAudit.Fresh.index_run _ _ _ _).mp render.run
    cases eq
    have define := state.ready.definition arrays live format v
    have next := state.add v idx format
    rw [newLength,ite_eq_left lt,Nat.max_eq_left (by omega)] at next
    obtain ⟨last,cell,done,found,correct⟩ := ih (Heap.get_set h o _) next (by simp;omega)
    rw [List.length_append,List.length_singleton] at done
    rw [List.append_assoc,List.singleton_append] at correct
    rw [fill_cons]
    exact ⟨_,_,render.bind (define.bind done),found,correct⟩

theorem length_set (arrays : Arrays δ) (live : h.objects o = some c)
    (state : Contents proto n vs c) (w : Nat) (small : n+w < 2^32) :
    Runs δ h (set o lengthKey (.number (Number.ofInt (n+w))) true)
      (h.set o (extended c (n+w))) (.ok ()) ∧
      Contents proto (n+w) vs (extended c (n+w)) := by
  have ready : Ready c (lengthAfter n) := by
    rw [lengthAfter,Nat.min_eq_left (by omega)]
    exact state.ready
  have run := (ArrayLiteralAudit.holes_iff arrays live ready w
    (final := h.set o (extended c (n+w))) (out := .ok (n+w))).mpr (by rw [ite_eq_left small]; exact ⟨rfl,rfl⟩)
  unfold LiteralObjects.accumulateElision at run
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.question_iff] at run
  rcases run with ⟨_,_,write,finish⟩|⟨_,_,absurd⟩
  · cases finish
    refine ⟨write,ArrayLiteralAudit.extend_ready state.ready (by omega) small,state.parent,?_,?_⟩
    · intro k j idx;simpa [extended,Ordinary.put,ArrayInstances.not_length idx] using state.entries _ _ idx
    · intro k ne other;simpa [extended,Ordinary.put,ne] using state.other _ ne other
  · contradiction

end Array

end Ecma262.Runtime.StandardConstructors
