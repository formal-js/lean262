module

public import Ecma262.Runtime.ProxyReentry.Facts

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}


theorem conceal_ok (c : Coherent s)
    (run : eval (bounded s act) (conceal t k) h f (.ok ())) :
    ∀ p, (k,p) ∉ s.stable := by
  obtain ⟨i,y,found,more⟩ := read run
  intro p mem
  obtain ⟨b,rfl,allowed⟩ := (ask found).1.lock mem
  have fixed := (locked (c.frozen _ _ mem) allowed).1
  simp only [fixed,Bool.false_eq_true,ite_false] at more
  exact impossible more

theorem own_ok {ext : Bool} (c : Coherent s) (found : Fits s (.own k) old)
    (size : Fits s .extensible ext)
    (yes : permits ext old (fullDescriptor b) = true) : Fits s (.own k) (some b) := by
  constructor
  · by_cases excluded : s.excluded k = true
    · rw [found.miss excluded,size.closed (c.excluded k excluded)] at yes
      exact Bool.noConfusion ((ProxyAudit.missing _ _).mp yes).1
    simp [Invariants.History.normalOK,excluded]
  intro j p mem
  by_cases same : k = j
  · subst j
    obtain ⟨b',rfl,allowed⟩ := found.lock mem
    have valid := ((existing _ _ _).mp yes).1
    rw [merge_full] at valid
    simpa [respectsProperty] using allowed_trans _ _ _ allowed valid
  simp [respectsProperty,same]

theorem define_ok {ext : Bool} {d : Descriptor} (c : Coherent s)
    (found : Fits s (.own k) old) (size : Fits s .extensible ext)
    (yes : permits ext old d = true) : Fits s (.defineOwn k d) true := by
  constructor
  · by_cases excluded : s.excluded k = true
    · rw [found.miss excluded,size.closed (c.excluded k excluded)] at yes
      exact Bool.noConfusion ((ProxyAudit.missing _ _).mp yes).1
    simp [Invariants.History.normalOK,excluded]
  intro j p mem
  by_cases same : k = j
  · subst j
    obtain ⟨b',rfl,allowed⟩ := found.lock mem
    rcases (locked (c.frozen _ _ mem) allowed).2 with ⟨v,eq⟩|rfl
    · simp [respectsProperty,definitionPermitted,eq]
    exact accepted_definition (c.frozen _ _ mem) yes _
  simp [respectsProperty,same]

theorem get_ok {recv : Value} (c : Coherent s) (found : Fits s (.own k) old)
    (yes : canRead v old) : Fits s (.get k recv) v := by
  refine ⟨rfl,?_⟩
  intro j p mem
  by_cases same : k = j
  · subst j
    obtain ⟨b',rfl,allowed⟩ := found.lock mem
    rcases (locked (c.frozen _ _ mem) allowed).2 with ⟨w,eq⟩|rfl
    · rcases p with ⟨_,_,_|_⟩ <;> cases eq <;> simp [respectsProperty,Proxy.validGet]
    simpa [respectsProperty] using (validGet _ _).mpr yes
  simp [respectsProperty,same]

theorem set_ok {recv : Value} (c : Coherent s) (found : Fits s (.own k) old)
    (yes : canWrite v old) : Fits s (.set k v recv) true := by
  refine ⟨rfl,?_⟩
  intro j p mem
  by_cases same : k = j
  · subst j
    obtain ⟨b',rfl,allowed⟩ := found.lock mem
    rcases (locked (c.frozen _ _ mem) allowed).2 with ⟨w,eq⟩|rfl
    · rcases p with ⟨_,_,_|_⟩ <;> cases eq <;> simp [respectsProperty,Proxy.validSet]
    simpa [respectsProperty] using (validSet _ _).mpr yes
  simp [respectsProperty,same]

theorem stable_ok {value : Option ObjectId} (c : Coherent s)
    (run : eval (bounded s act) (stable t value) h f (.ok ())) :
    s.prototype.all (· == value) = true := by
  cases eq : s.prototype with
  | none => rfl
  | some obj =>
    obtain ⟨_,ext,query,more⟩ := read run
    have closed := (ask query).1.closed (c.proto obj eq)
    rw [closed,ite_eq_right (by decide)] at more
    obtain ⟨_,_,get,guarded⟩ := read more
    have same := ((ask get).2 _ eq).trans (checked guarded).1.symm
    simp [same]

theorem scan_lock {ks : List Key} {parts : List Key × List Key} (c : Coherent s)
    (run : eval (bounded s act) (scan t ks) h f (.ok parts))
    (key : k ∈ ks) (mem : (k,p) ∈ s.stable) : k ∈ parts.1 := by
  induction ks generalizing h f parts with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨_,_,check,next⟩ := read run
    obtain ⟨_,_,tail,done⟩ := read next
    cases finish done
    rcases List.mem_cons.mp key with rfl|occ
    · obtain ⟨q,rfl,valid⟩ := (ask check).1.lock mem
      simp [classify,(locked (c.frozen _ _ mem) valid).1]
    have found := ih tail occ
    unfold classify
    split
    · exact .tail _ found
    exact found

theorem keys_ok {ks : List Key} {result : List Key} (c : Coherent s) (nodup : ks.Nodup)
    (ok : eval (bounded s act) (compare t ks) h f (.ok result)) : Fits s .ownKeys result := by
  obtain ⟨_,_,ext,more⟩ := read ok
  obtain ⟨_,_,keys,more⟩ := read more
  obtain ⟨_,_,parts,check⟩ := read more
  obtain ⟨valid,rfl⟩ := checked check
  have given := (ask keys).1
  constructor
  · have clean := given.normal
    simp only [Invariants.History.normalOK,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',List.any_eq_false] at clean ⊢
    refine ⟨nodup,?_⟩
    intro j mem
    by_cases eq : s.excluded j = true
    · rw [(ask ext).1.closed (c.excluded _ eq)] at valid
      exact clean.2 _ ((Proxy.closed_keys _ _ _ valid j).mp mem)
    exact eq
  intro k p mem
  have isKey : k ∈ _ := List.contains_iff_mem.mp (given.stable _ _ mem)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 _ (scan_lock c parts isKey mem)

end Ecma262.Runtime.ProxyReentry
