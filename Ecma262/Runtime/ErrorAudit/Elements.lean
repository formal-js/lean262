module

public import Ecma262.Runtime.ErrorAudit.Public
public import Ecma262.Runtime.ObjectLists.Array

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Aggregate
open DestructuringAudit.Fresh
open ObjectLists (Placed array)
variable {vs : List Value} {i j : Nat} {a : ObjectId} {d : Cell} {idx : Key}

private theorem unchanged (p : Placed a h c i vs final) (diff : o ≠ a) :
    final.objects o = h.objects o := by
  induction vs generalizing c h i with
  | nil => rw [Placed] at p; rw [p]
  | cons v vs ih =>
    rw [Placed] at p
    obtain ⟨s,fmt,p⟩ := p
    exact (ih p).trans (Heap.get_other _ _ _ _ diff)

theorem preserve (made : array r vs h final (.ok a)) (diff : o ≠ a) :
    final.objects o = h.objects o := by
  obtain ⟨_,_,eq,p⟩ := made; cases eq
  exact (unchanged p diff).trans (Heap.get_other _ _ _ _ diff)

private theorem earlier (p : Placed a h c i vs final)
    (here : h.objects a = some c) (ready : Ready c (lengthAfter i))
    (there : final.objects a = some d)
    (pos : Ordinary.arrayIndex idx = some j) (before : j < i) :
    d.base.own idx = c.base.own idx := by
  induction vs generalizing c h i with
  | nil =>
    rw [Placed] at p; rw [p,here] at there; cases there; rfl
  | cons v vs ih =>
    rw [Placed] at p
    obtain ⟨s,fmt,p⟩ := p
    have changed := ready.install fmt v
    have next := changed.ready
    rw [next_length] at next
    have diff : idx ≠ .str s := by
      rintro rfl
      have := ((array_index fmt).mp pos).1; omega
    have len : idx ≠ lengthKey := by
      intro eq; rw [eq,show Ordinary.arrayIndex lengthKey = none from by decide +kernel] at pos
      contradiction
    exact (ih p (Heap.get_set ..) next (by omega)).trans (changed.kept idx diff len)

private theorem element (p : Placed a h c i vs final)
    (ready : Ready c (lengthAfter i)) (there : final.objects a = some d)
    (pos : Ordinary.arrayIndex idx = some (i+j)) (entry : vs[j]? = some v) :
    d.base.own idx = some (data v) := by
  induction vs generalizing c h i j with
  | nil => simp at entry
  | cons x xs ih =>
    rw [Placed] at p
    obtain ⟨s,fmt,p⟩ := p
    have changed := ready.install fmt x
    have next := changed.ready
    rw [next_length] at next
    cases j with
    | zero =>
      simp at entry; subst x
      have bound : i < 2^32 - 1 := by
        have := ((Index.fast_path (fun _ _ => false) idx i).mp pos).2; omega
      have eq := ArrayInstances.index_unique pos ((array_index fmt).mpr ⟨rfl,bound⟩)
      have keep := earlier p (Heap.get_set ..) next there pos (by omega)
      rw [keep,eq]; exact changed.written
    | succ j =>
      apply ih p next (j := j) _ entry
      rwa [show i + 1 + j = i + (j + 1) by omega]

/-- The array is allocated after exhaustion. The length bound is on an
Array's length, not a bound on collection. Even if the list extends past
the last array index, every array index below the length retains the
original value, and all non-index writes are recorded by Placed. -/
theorem entries (made : array r vs h final (.ok a)) :
    h.objects a = none ∧ ∃ d, final.objects a = some d ∧
      Ready d (lengthAfter vs.length) ∧ d.base.prototype = some r.arrayProto ∧
      ∀ idx j v, Ordinary.arrayIndex idx = some j → vs[j]? = some v →
        d.base.own idx = some (data v) := by
  obtain ⟨fresh,d,seen,ready,proto⟩ := ObjectLists.length made
  refine ⟨fresh,d,seen,ready,proto,?_⟩
  obtain ⟨_,_,eq,p⟩ := made; cases eq
  intro idx j v pos entry
  exact element p (ready_new r) seen (by rw [Nat.zero_add]; exact pos) entry

theorem field (ordinary : RegExpInstances.OrdinaryMethods δ)
    (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (ext : c.base.extensible = true) (empty : c.base.own (key "errors") = none) :
    ErrorFamilies.put δ o (key "errors") (.object a) h final out ↔
      final = h.set o (RealmStages.data c (key "errors") (.object a)) ∧ out = .ok () := by
  rw [← ErrorFamilies.run_put]
  have exact : TemplateAudit.Exact δ h (createNonEnumerableDataPropertyOrThrow o
      (key "errors") (.object a)) (h.set o (RealmStages.data c (key "errors") (.object a))) () := by
    apply TemplateAudit.Exact.define
    intro z answer
    rw [StringInstances.invoke_iff (p := saveChange o c _) found (ordinary _ _ _ _ kind plain),
      ArrayInstances.save_iff found]
    simp only [Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
    rfl
  exact exact _ _

end Aggregate
end Ecma262.Runtime.ErrorAudit
