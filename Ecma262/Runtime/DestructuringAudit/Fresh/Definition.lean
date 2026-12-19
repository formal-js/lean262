module

public import Ecma262.Runtime.DestructuringAudit.Fresh.Keys
public import Ecma262.Runtime.DestructuringAudit.Rest
public import Ecma262.Runtime.TemplateAudit.Operations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit.Fresh
open ArrayInstances Invariants
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
open TemplateAudit (Arrays Exact)

def data (v : Value) : Property := ⟨.data v true,true,true⟩

/-- Local invariant at a definition site. No assumption of a previously
absent key is made. A later iteration may write the same key again. -/
structure Ready (c : Cell) (n : Nat) : Prop where
  valid : arrayObject c
  shape : Shape c.base n true
  extensible : c.base.extensible = true
  defaultData : ∀ k p, k ≠ lengthKey → c.base.own k = some p → ∃ v, p = data v

variable {δ : Dispatch} {h final : Heap} {o : ObjectId} {c : Cell}
  {k : Key} {n i : Nat} {v : Value} {s : JSString}

theorem ready_new (r : Realm) : Ready (ArrayInstances.initial r 0) 0 := by
  obtain ⟨valid,_,ext,_,len,absent⟩ := initial_properties r none (n := 0) (by decide)
  refine ⟨valid,shape_at valid ⟨by decide,len⟩,ext,?_⟩
  intro k p ne found
  rw [absent k ne] at found
  contradiction

theorem Ready.allows (ok : Ready c n) (ne : k ≠ lengthKey) (v : Value) :
    Descriptor.validate c.base.extensible (dataDescriptor v) (c.base.own k) = some (data v) := by
  cases existing : c.base.own k with
  | none => rw [ok.extensible]; rfl
  | some p =>
    obtain ⟨_,rfl⟩ := ok.defaultData k p ne existing
    rfl

def newLength (n i : Nat) : Nat :=
  if i < 2^32 - 1 then max n (i+1) else n

def install (c : Cell) (n i : Nat) (k : Key) (v : Value) : Cell :=
  let a := c.base.put k (data v)
  { c with base := if i < 2^32 - 1 then afterIndex a n i else a }

structure Changed (c b : Cell) (n i : Nat) (k : Key) (v : Value) : Prop where
  ready : Ready b (newLength n i)
  proto : b.base.prototype = c.base.prototype
  written : b.base.own k = some (data v)
  kept : ∀ l, l ≠ k → l ≠ lengthKey → b.base.own l = c.base.own l

private theorem update {a : Ordinary} (ok : Ready c n)
    (shape : Shape a (newLength n i) true) (proto : a.prototype = c.base.prototype)
    (ext : a.extensible = c.base.extensible) (written : a.own k = some (data v))
    (kept : ∀ l, l ≠ k → l ≠ lengthKey → a.own l = c.base.own l) :
    Changed c {c with base := a} n i k v := by
  refine ⟨⟨replace ok.valid shape,shape,ext.trans ok.extensible,?_⟩,proto,written,kept⟩
  intro l p ne current
  change a.own l = some p at current
  by_cases same : l = k
  · subst l
    exact ⟨v,Option.some.inj (current.symm.trans written)⟩
  · exact ok.defaultData _ _ ne ((kept l same ne).symm.trans current)

theorem Ready.install (ok : Ready c n) (format : Number.ToString (Number.ofInt i) decimal s)
    (v : Value) : Changed c (install c n i (.str s) v) n i (.str s) v := by
  have ne := Fresh.not_length format
  have allowed := ok.allows ne v
  dsimp only [Fresh.install]
  by_cases small : i < 2^32 - 1
  · have idx := (array_index format).mpr ⟨rfl,small⟩
    have result := define_element ok.shape idx (by simp) allowed
    rw [ite_eq_left small]
    refine update ok ?_ result.proto result.extensible result.element result.kept
    rw [newLength,ite_eq_left small]; exact result.shape
  · have nonindex : Ordinary.arrayIndex (.str s) = none :=
      (classification format).trans (ite_eq_right small)
    rw [ite_eq_right small]
    refine update ok ?_ rfl rfl ?_ ?_
    · rw [newLength,ite_eq_right small]
      exact TemplateAudit.shape_put ok.shape ne (by simp [nonindex]) _
    · simp [Ordinary.put]
    · intro l diff _
      simp [Ordinary.put,diff]


/-- The array exotic path may extend length for an indexed write and
uses ordinary [[DefineOwnProperty]] for larger counters. -/
theorem Ready.definition (ok : Ready c n) (arrays : Arrays δ) (found : h.objects o = some c)
    (format : Number.ToString (Number.ofInt i) decimal s) (v : Value) :
    Exact δ h (createDataPropertyOrThrow o (.str s) v)
        (h.set o (Fresh.install c n i (.str s) v)) () := by
  have ne := Fresh.not_length format
  have valid := ok.allows ne v
  dsimp only [Fresh.install]
  by_cases small : i < 2^32-1
  · rw [ite_eq_left small]
    obtain ⟨_,use⟩ := arrays h o c ok.valid
    apply TemplateAudit.Exact.define
    intro last out
    rw [invoked_define found use,define_index found ok.shape ((array_index format).mpr ⟨rfl,small⟩),
      ite_eq_right (by simp : ¬ (i ≥ n ∧ true = false)),valid]
  · rw [ite_eq_right small]
    exact TemplateAudit.nonindex arrays found ok.valid ne
      ((classification format).trans (ite_eq_right small)) valid

/-- All decimal choices are retained. No modeled outcome is abrupt,
and the entire final heap is determined once the rendering is fixed. -/
theorem append_iff (arrays : Arrays δ) (found : h.objects o = some c)
    (ok : Ready c n) (i : Nat) (v : Value) :
    appendValue δ o i v h final out ↔
      ∃ s, Number.ToString (Number.ofInt i) decimal s ∧
        final = h.set o (install c n i (.str s) v) ∧ out = .ok () := by
  unfold appendValue ReferenceRecords.followed
  constructor
  · rintro (⟨_,k,formatted,wrote⟩|⟨_,bad,_⟩)
    · obtain ⟨rfl,s,format,eq⟩ := (index_run i δ _ _).mp formatted
      cases eq
      rw [← run_define] at wrote
      exact ⟨_,format,(ok.definition arrays found format v _ _).mp wrote⟩
    · obtain ⟨_,_,_,eq⟩ := (index_run i δ _ _).mp bad
      cases eq
  · rintro ⟨s,format,last⟩
    refine .inl ⟨h,.str s,(index_run i δ h h).mpr ⟨rfl,s,format,rfl⟩,?_⟩
    simp only [← run_define]
    exact (ok.definition arrays found format v _ _).mpr last

theorem normal_append (arrays : Arrays δ) (found : h.objects o = some c)
    (ok : Ready c n) (i : Nat) (v : Value) :
    ∃ final b s, appendValue δ o i v h final (.ok ()) ∧
      Number.ToString (Number.ofInt i) decimal s ∧ final.objects o = some b ∧
      Changed c b n i (.str s) v := by
  obtain ⟨s,format⟩ := Number.ToString.total (Number.ofInt i) decimal
  exact ⟨_,_,_,(append_iff arrays found ok i v).mpr ⟨s,format,rfl,rfl⟩,
    format,Heap.get_set ..,ok.install format v⟩


theorem no_failed_definition (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (found : h.objects o = some c) (ok : Ready c n)
    (i : Nat) (v : Value) (err : Abrupt) :
    ¬ appendValue (ecmaDispatch r opts host policy) o i v h final (.error err) := by
  rw [append_iff (TemplateAudit.ecma r opts host policy) found ok]
  simp

def lengthAfter (i : Nat) := min i (2^32 - 1)

theorem next_length (i : Nat) : newLength (lengthAfter i) i = lengthAfter (i+1) := by
  unfold newLength lengthAfter
  split <;> omega

/-- A duplicate definition (including duplicates due to 𝔽 rounding)
installs the last value, preserves all other data and leaves a saturated
length unchanged. -/
theorem overwrite (ok : Ready c (2^32-1)) (large : 2^32-1 ≤ i)
    (format : Number.ToString (Number.ofInt i) decimal s) (v : Value) :
    let b := install c (2^32-1) i (.str s) v
    Ready b (2^32-1) ∧ b.base.own (.str s) = some (data v) ∧
      ∀ k, k ≠ .str s → b.base.own k = c.base.own k := by
  have post := ok.install format v
  refine ⟨?_,post.written,?_⟩
  · simpa only [newLength,ite_eq_right (Nat.not_lt.mpr large)] using post.ready
  · intro k ne
    simp only [install,ite_eq_right (Nat.not_lt.mpr large),Ordinary.put,ite_eq_right ne]

end Ecma262.Runtime.DestructuringAudit.Fresh
