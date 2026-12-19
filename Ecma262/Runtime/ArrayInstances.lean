module

public import Ecma262.Runtime.ArrayInstances.Preservation
public import Ecma262.Runtime.ArrayInstances.Coercion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants Number
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell} {r : Realm}

/-- ArrayCreate installs only length, with the requested prototype or the
intrinsic Array prototype from the operation's realm. -/
def initial (r : Realm) (n : Nat) (proto : Option ObjectId := none) : Cell :=
  {base := arrayBase (some (proto.getD r.arrayProto)) n,flavor := .array}

theorem create_iff {out : Outcome ObjectId} :
    Runs δ h (arrayCreate r n proto) h' out ↔
      if n < 2^32 then
        ∃ o, h.objects o = none ∧ h' = h.set o (initial r n proto) ∧ out = .ok o
      else h' = h ∧ out = .error (.fault .rangeError) := by
  by_cases small : n < 2^32
  · rw [arrayCreate,ite_eq_right (by omega : ¬ n > 4294967295),ite_eq_left small]
    exact alloc_iff
  · rw [arrayCreate,ite_eq_left (by omega : n > 4294967295),ite_eq_right small]
    exact done_iff

theorem initial_properties (r : Realm) (proto : Option ObjectId) (bound : n < 2^32) :
    let c := initial r n proto
    arrayObject c ∧ c.base.prototype = some (proto.getD r.arrayProto) ∧
    c.base.extensible = true ∧ c.base.order = [lengthKey] ∧
    c.base.own lengthKey = some (lengthProp n true) ∧
    ∀ k, k ≠ lengthKey → c.base.own k = none := by
  refine ⟨new_array _ _ bound,rfl,rfl,rfl,array_new_length _ _,?_⟩
  intro k ne
  simp [initial,arrayBase,Ordinary.put,ne,Ordinary.create]

theorem integral {a : Ordinary} (shape : Shape a n x) :
    (ofInt n).isIntegral = true ∧
    ∃ m, ofInt n = finite false m ∧ ticks m = n * scale := by
  have b := shape.bound
  obtain ⟨m,eq⟩ := Index.representable n (by omega)
  exact ⟨by rw [Index.exact_integer eq,isIntegral,eq,Nat.mul_mod_left]; rfl,m,Index.exact_integer eq,eq⟩

/-- The instance length is numerically greater even than non-configurable
own indices. The result is independent of decimal conversion choices. -/
theorem above_elements {a : Ordinary} (shape : Shape a n x)
    (index : Index.ArrayIndex choice k i) (own : a.own k = some p) :
    (ofInt i).lessThan (ofInt n) = some true := by
  have b := shape.bound
  have lt := shape.elements k i ((Index.fast_path choice _ _).mpr index) (by simp [own])
  obtain ⟨m,eq⟩ := Index.representable n (by omega)
  obtain ⟨u,eq'⟩ := Index.representable i (by omega)
  rw [Index.exact_integer eq,Index.exact_integer eq',lessThan,eq',eq]
  have small := Nat.mul_lt_mul_of_pos_right lt (by decide : 0 < scale)
  exact congrArg some (decide_eq_true (Int.ofNat_lt.mpr small))

/-- The enumerable own elements form an ordered subset of the indices.
Non-enumerable indexed properties still constrain the length. -/
def enumerableElements (a : Ordinary) : List (Nat × Key) :=
  (high a 0).reverse.filter fun p => (a.own p.2).any Property.enumerable

theorem enumerable_iff {a : Ordinary} (shape : Shape a n x) (choice : NumericText.Choice) :
    (i,k) ∈ enumerableElements a ↔ i < n ∧ Index.ArrayIndex choice k i ∧
      ∃ p, a.own k = some p ∧ p.enumerable = true := by
  rw [enumerableElements,List.mem_filter,List.mem_reverse,high_iff,Index.fast_path choice]
  constructor
  · rintro ⟨⟨present,idx,_⟩,en⟩
    have lt := shape.elements k i ((Index.fast_path _ _ _).mpr idx) (by intro absent; simp [absent] at present)
    refine ⟨lt,idx,?_⟩
    cases found : a.own k with
    | none => simp [found] at present
    | some p => exact ⟨p,rfl,by simpa [found] using en⟩
  · rintro ⟨_,idx,p,own,en⟩
    exact ⟨⟨by simp [own],idx,Nat.zero_le _⟩,by simp [own,en]⟩

theorem enumerable_order (a : Ordinary) :
    (enumerableElements a).Pairwise (fun x y => x.1 ≤ y.1) := by
  apply List.Pairwise.filter
  rw [List.pairwise_reverse]
  exact high_sorted a 0

/-- The length adjustment computes the exact binary64 sum, including
the largest index, whose successor is a length but no longer an index. -/
theorem increment (idx : Ordinary.arrayIndex k = some i) :
    (ofInt i).add one = ofInt ((i+1 : Nat) : Int) := by
  have b := index_bound idx
  obtain ⟨m,eq⟩ := Index.representable i (by omega)
  have oneEq : one = ofInt (1 : Nat) := by decide +kernel
  obtain ⟨u,eq'⟩ := Index.representable 1 (by decide)
  rw [oneEq,Index.exact_integer eq,Index.exact_integer eq',add,eq',eq]
  change roundTicks (decide ((↑(i*scale) + ↑(1*scale) : Int) < 0) || false)
    (↑(i*scale) + ↑(1*scale) : Int).natAbs 1 _ = ofInt ((i+1 : Nat) : Int)
  rw [← Int.natCast_add,← Nat.add_mul,Bool.or_false]
  simp only [Int.not_lt.mpr (Int.natCast_nonneg _),decide_false,Int.natAbs_natCast,ofInt]

def UsesArray (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell) (r : Realm) :=
  ∀ {α : Type} (m : Method α), δ.body h.contexts o c m = arrayBody r o c m

theorem ecma_array (initialRealm : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (h : Heap) (o : ObjectId) (valid : arrayObject c) :
    UsesArray (ecmaDispatch initialRealm opts host sort) h o c
      ((h.contexts.head?.map ExecutionContext.realm).getD initialRealm) := by
  intro α m
  simp only [ecmaDispatch,runtimeDispatch,valid.1,valid.2.1,objectDispatch]
  rfl

theorem method_iff {m : Method α} {p : Program α} {out : Outcome α}
    (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (body : arrayBody r o c m = some p) :
    Runs δ h (invoke o m) h' out ↔ Runs δ h p h' out := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨a,code,found,eq,run⟩
    rw [live] at found
    cases found
    rw [dispatch,body] at eq
    cases eq
    exact run
  · exact fun run => ⟨_,_,live,(dispatch m).trans body,run⟩

theorem invoked_define (live : h.objects o = some c) (dispatch : UsesArray δ h o c r) :
    Runs δ h (invoke o (.defineOwn k d)) h' out ↔ Runs δ h (arrayDefine r o c k d) h' out :=
  method_iff live dispatch rfl

theorem invoked_delete (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (valid : arrayObject c) (run : Runs δ h (invoke o (.delete k)) h' out) : Live h' o :=
  delete_preserves live valid
    ((method_iff (p := saveChange o c (c.base.delete k)) live dispatch rfl).mp run)

private theorem query {m : Method α} {p : α → Program β} {out : Outcome β}
    (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (body : arrayBody r o c m = some (.done a)) :
    Runs δ h (Program.bind (invoke o m) p) h' out ↔ Runs δ h (p a) h' out := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨mid,answer,first,tail⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp ((method_iff live dispatch body).mp first)
    exact tail
  · exact fun run => ⟨_,_,(method_iff live dispatch body).mpr .done,run⟩

/-- Inheritance is via the actual prototype with the receiver preserved.
This also covers an inherited index beyond the instance's own length. -/
theorem inherited (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (absent : c.base.own k = none) (proto : c.base.prototype = some p) :
    Runs δ h (invoke o (.get k receiver)) h' out ↔
    Runs δ h (invoke p (.get k receiver)) h' out := by
  rw [method_iff (p := ordinaryGet o k receiver) live dispatch rfl]
  simp only [ordinaryGet,show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl]
  rw [query (a := c.base.own k) live dispatch rfl,absent]
  dsimp only
  rw [query (a := c.base.prototype) live dispatch rfl,proto]

theorem read_length (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (shape : Shape c.base n x) :
    Runs δ h (invoke o (.get lengthKey receiver)) h' out ↔
      h' = h ∧ out = .ok (.number (ofInt n)) := by
  rw [method_iff (p := ordinaryGet o lengthKey receiver) live dispatch rfl]
  simp only [ordinaryGet,show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl]
  rw [query (a := c.base.own lengthKey) live dispatch rfl,shape.length]
  exact done_iff

theorem invoked_preserves (live : h.objects o = some c) (dispatch : UsesArray δ h o c r)
    (valid : arrayObject c) (callbacks : ConversionInvariant δ r h o k d)
    (run : Runs δ h (invoke o (.defineOwn k d)) h' (.ok ok)) : Live h' o :=
  define_preserves live valid callbacks ((invoked_define live dispatch).mp run)

end Ecma262.Runtime.ArrayInstances
