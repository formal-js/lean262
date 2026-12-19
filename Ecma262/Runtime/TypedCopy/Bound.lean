module

public import Ecma262.Runtime.TypedCopy.Overlap
public import Ecma262.Runtime.TypedIndex.Fixed
public import Ecma262.Runtime.FundamentalConstructors.Primitive

@[expose] public section

namespace Ecma262.Runtime.TypedCopy.Overlap
open ReferenceRecords TypedMoves TypedIndex Memory
open TypedConstructors (instanceCell localBuffer currentRealm)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r base : Realm} {h f : Heap} {obj src dest buf ctor : ObjectId}
    {x : Fin 256} {xs : Bytes} {i n : Nat} {c : Cell}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch base opts host policy

def source (r : Realm) (buf ctor : ObjectId) (n : Nat) : Cell :=
  let v := instanceCell (r.typedProto .u8) (fixedTypedArray buf .u8 0 n)
  {v with base := v.base.put (key "constructor") ⟨.data (.object ctor) true,true,true⟩}

def target (r : Realm) (buf : ObjectId) (n : Nat) :=
  instanceCell (r.typedProto .u8) (fixedTypedArray buf .u8 1 n)

/-- Object.bind(null, dest) with its own @@species set to itself. When
constructed, the bound function substitutes Object as the new target.
Object receives dest as the first argument and returns that identity. -/
def bound (r : Realm) (dest ctor : ObjectId) : Cell :=
  {base := (Ordinary.create (some r.functionProto)).put (.sym r.speciesSymbol)
      ⟨.data (.object ctor) true,true,true⟩
   flavor := .bound r.objectConstructor .null [.object dest]
   callable := true
   constructor := true}

theorem ctor_key (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (typedArrayKey r (key "constructor")) h (.ok none) := by
  apply (Index.canonical_runs r.options (lit "constructor") δ h h _).mpr
  refine ⟨rfl,_,rfl,?_⟩
  unfold Index.Canonical
  rw [ite_eq_right (by decide)]
  refine ⟨lit "NaN",rfl,?_⟩
  rw [ite_eq_right (by decide)]

theorem selection (found : h.objects src = some (source r buf ctor n))
    (maker : h.objects ctor = some (bound r dest ctor)) :
    PromiseAudit.species dispatch r src (r.typedConstructor .u8) h h (.ok ctor) := by
  let keyC := key "constructor"
  let current := currentRealm h base
  let v := source r buf ctor n
  have own : Runs dispatch h (invoke src (.own keyC)) h
      (.ok (some ⟨.data (.object ctor) true,true,true⟩)) := by
    apply (StringInstances.invoke_iff found (p := typedOwn current src v keyC) rfl).mpr
    exact Runs.bind_normal (ctor_key current dispatch h) .done
  have lookup : method dispatch src (.get keyC (.object src)) h h (.ok (.object ctor)) := by
    refine ⟨_,typedGet current src keyC (.object src),found,rfl,?_⟩
    apply Runs.bind_normal (ctor_key current dispatch h)
    exact Runs.bind_normal own .done
  have sym : method dispatch ctor (.get (.sym r.speciesSymbol) (.object ctor)) h h (.ok (.object ctor)) := by
    rw [← run_invoke]
    exact (ProxyAudit.exact_data (k := .sym r.speciesSymbol) (w := true) (e := true) (b := true)
      (v := .object ctor) maker ⟨rfl,fun _ => rfl⟩ (by simp [bound,Ordinary.put]) (.object ctor)).run
  refine .inl ⟨_,_,lookup,?_⟩
  simp only [reduceCtorEq,ite_false]
  refine .inl ⟨h,ctor,⟨rfl,rfl⟩,.inl ⟨_,_,sym,?_⟩⟩
  simp only [reduceCtorEq,or_self,ite_false]
  exact .inl ⟨h,true,.inl ⟨_,_,⟨_,maker,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

theorem alias (installed : FundamentalConstructors.Installed r h .object)
    (maker : h.objects ctor = some (bound r dest ctor)) (args : List Value) :
    method dispatch ctor (.construct args ctor) h h (.ok dest) := by
  refine ⟨_,construct r.objectConstructor (.object dest :: args) (some r.objectConstructor),
    maker,?_,?_⟩
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,bound,boundBody]
  · exact (FundamentalConstructors.existing (initial := base) (opts := opts) (host := host)
      (policy := policy) installed dest args .null).1

def actual (obj buf : ObjectId) (i n : Nat) : TypedWitness :=
  ⟨obj,fixedTypedArray buf .u8 i n,some (1*(n+1))⟩

theorem good (found : h.objects obj = some c)
    (slot : c.typedArray = some (fixedTypedArray buf .u8 i n))
    (data : h.objects buf = some (localBuffer r .u8 (n+1) xs)) (fit : i ≤ 1) :
    validate δ (.object obj) h h (.ok (actual obj buf i n)) := by
  let b : BufferSlots := {data := some (.localBytes xs),byteLength := 1*(n+1)}
  have ok : (actual obj buf i n).outOfBounds = false := by
    simp [actual,TypedWitness.outOfBounds,fixedTypedArray,Buffer.Element.size]
    omega
  apply (fixed_validate (view := fixedTypedArray buf .u8 i n) (b := b) found slot data rfl rfl).mpr
  change _ ∧ _ = (if (actual obj buf i n).outOfBounds then _ else _)
  rw [ok]
  exact ⟨rfl,rfl⟩

theorem create (installed : FundamentalConstructors.Installed r h .object)
    (maker : h.objects ctor = some (bound r dest ctor))
    (found : h.objects src = some (source r buf ctor n))
    (output : h.objects dest = some (target r buf n))
    (data : h.objects buf = some (localBuffer r .u8 (n+1) xs))
    (limit : n ≤ 2^53) :
    species dispatch r src [.number (.ofInt n)] h h (.ok dest) := by
  refine species_ok.mpr ⟨fixedTypedArray buf .u8 0 n,h,ctor,fixedTypedArray buf .u8 1 n,
    slots_ok.mpr ⟨rfl,_,found,rfl⟩,selection found maker,?_,slots_ok.mpr ⟨rfl,_,output,rfl⟩,rfl⟩
  refine construct_ok.mpr ⟨h,actual dest buf 1 n,alias installed maker _,?_,?_⟩
  · change run dispatch _ _ _ _
    rw [run_validate]
    exact good output rfl data (Nat.le_refl _)
  · apply Bool.eq_false_iff.mpr
    intro bad; apply (Nat.lt_irrefl n); exact (exact_test (size := n) limit).mp bad

end Ecma262.Runtime.TypedCopy.Overlap
