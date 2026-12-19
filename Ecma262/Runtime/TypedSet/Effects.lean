module

public import Ecma262.Runtime.TypedSet.Fixed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit Memory
open RegExpReplaceAudit (decimalKey readKey readLength)
open TypedIndex (slots slots_at convert valid bounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {dst src buf fn : ObjectId}
    {dc backing : Cell} {b : BufferSlots}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {e : Abrupt} {off : Option Nat} {source : Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Exact abrupt outcomes of the array-like path. Once the initial
checks succeed, an error has precisely an already-completed prefix
followed by a failing Get or TypedArraySetElement. -/
theorem array_error :
    Runs δ h (TypedFn.setFromArrayLike r dst off source) f (.error e) ↔
      bounds δ dst h f (.error e) ∨
      ∃ a d, bounds δ dst h a (.ok d) ∧
      (objectFor r source a f (.error e) ∨
        ∃ b obj, objectFor r source a b (.ok obj) ∧
        (readLength δ r obj lengthKey b f (.error e) ∨
          ∃ c len, readLength δ r obj lengthKey b c (.ok len) ∧
          (extent off d.length len c f (.error e) ∨
            ∃ m start, extent off d.length len c m (.ok start) ∧
            ∃ j < len, ∃ mid, ArrayMoves.Prefix (fromIndex δ r dst obj start) 0 j m mid ∧
            ∃ key, Index.Spelling key j ∧
              (readKey δ obj key mid f (.error e) ∨
                ∃ k v, readKey δ obj key mid k (.ok v) ∧
                  writeElement δ r dst (Number.ofInt ((start+j : Nat) : Int)) v k f (.error e))))) := by
  change run δ _ h f _ ↔ _
  have perIndex (obj : ObjectId) (start j : Nat) (mid : Heap) :
      fromIndex δ r dst obj start j mid f (.error e) ↔
      ∃ key, Index.Spelling key j ∧
        (readKey δ obj key mid f (.error e) ∨
          ∃ k v, readKey δ obj key mid k (.ok v) ∧
            writeElement δ r dst (Number.ofInt ((start+j : Nat) : Int)) v k f (.error e)) := by
    rw [fromIndex,followed_error]
    constructor
    · rintro (⟨_,_,eq,_⟩ | ⟨_,key,⟨rfl,_,eq,spell⟩,fail⟩)
      · contradiction
      cases eq
      exact ⟨_,spell,followed_error.mp fail⟩
    · rintro ⟨key,spell,fail⟩
      exact .inr ⟨mid,key,⟨rfl,key,rfl,spell⟩,followed_error.mpr fail⟩
  simp only [run_arrayLike,arrayLike,followed_error,actions_error,Nat.zero_add,perIndex]

/-- An ordinary two-entry array-like. Its second value throws on
ToNumber. This is also a direct trace of the observable first write. -/
def throwingSource (x : Fin 256) (sym : SymbolId) : Cell :=
  let obj := (Ordinary.create none).put lengthKey ⟨.data (.number (.ofInt 2)) true,true,true⟩
  let obj := obj.put (key "0") ⟨.data (.number (.ofInt x.val)) true,true,true⟩
  {base := obj.put (key "1") ⟨.data (.symbol sym) true,true,true⟩}

private theorem read_own {obj : ObjectId} {c : Cell} {k : Key} {v : Value}
    (cell : h.objects obj = some c) (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (desc : c.base.own k = some ⟨.data v true,true,true⟩) :
    readKey dispatch obj k h h (.ok v) := by
  rw [readKey,←run_invoke]
  exact StandardConstructors.Generic.readOwn cell plain untyped desc

theorem index_zero {x y z : Fin 256} {sym : SymbolId}
    (target : h.objects dst = some dc) (toView : dc.typedArray = some (fixedTypedArray buf .u8 0 2))
    (source : h.objects src = some (throwingSource x sym))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes [y,z])) (size : b.byteLength = 2) :
    fromIndex dispatch r dst src 0 0 h
      (h.set buf (Uint8Audit.update backing b [x,z])) (.ok ()) := by
  have get : readKey dispatch src (key "0") h h (.ok (.number (.ofInt x.val))) :=
    read_own source rfl rfl rfl
  have ok : valid dispatch dst (.ofInt 0) h h (.ok true) := by
    apply (TypedIndex.fixed_valid target toView buffer slot
      (by simp [BufferSlots.growable,BufferSlots.isShared,data])).mpr
    rw [size,show b.detached = false by simp [BufferSlots.detached,data]]
    exact ⟨rfl,rfl⟩
  have write := Uint8Audit.writeByte (δ := dispatch) (j := 0) buffer slot data (by simp) x
  refine .inl ⟨h,key "0",⟨rfl,_,rfl,lit "0",rfl,by rw [digits];rfl⟩,.inl ⟨_,_,get,
    .inl ⟨_,_,(slots_at target toView).mpr ⟨rfl,rfl⟩,
    .inl ⟨h,.number (.ofInt x.val),.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩,.inl ⟨_,_,ok,?_⟩⟩⟩⟩⟩
  change store dispatch buf 0 .u8 (.number (.ofInt x.val)) _ _ _
  rw [←run_store]
  exact write

theorem partial_error {x y z : Fin 256} {sym : SymbolId}
    (target : h.objects dst = some dc) (toView : dc.typedArray = some (fixedTypedArray buf .u8 0 2))
    (source : h.objects src = some (throwingSource x sym))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes [y,z])) (size : b.byteLength = 2)
    (diff : dst ≠ buf) (apart : src ≠ buf) :
    Runs dispatch h (TypedFn.setFromArrayLike r dst (some 0) (.object src))
      (h.set buf (Uint8Audit.update backing b [x,z])) (.error (.fault .typeError)) := by
  let mid := h.set buf (Uint8Audit.update backing b [x,z])
  have remaining : mid.objects src = some (throwingSource x sym) :=
    (Heap.get_other _ _ _ _ apart).trans source
  have live : mid.objects dst = some dc := (Heap.get_other _ _ _ _ diff).trans target
  have check := fixed_bounds (δ := dispatch) target toView buffer slot
    (by simp [BufferSlots.growable,BufferSlots.isShared,data])
    (by simp [BufferSlots.detached,data]) (by rw [size];decide)
  have get : readKey dispatch src lengthKey h h (.ok (.number (.ofInt 2))) :=
    read_own source rfl rfl rfl
  have len : readLength dispatch r src lengthKey h h (.ok 2) :=
    .inl ⟨_,_,get,.inl ⟨h,.finite 2,⟨rfl,rfl⟩,rfl,rfl⟩⟩
  have last : readKey dispatch src (key "1") mid mid (.ok (.symbol sym)) :=
    read_own remaining rfl rfl rfl
  apply array_error.mpr
  refine .inr ⟨_,_,check,.inr ⟨h,src,⟨rfl,rfl⟩,.inr ⟨_,_,len,.inr ⟨h,0,
    extent_iff.mpr ⟨rfl,Nat.le_refl _,rfl⟩,1,by decide,mid,
    .cons (index_zero target toView source buffer slot data size) .nil,
    key "1",⟨lit "1",rfl,by rw [digits];rfl⟩,.inr ⟨_,_,last,?_⟩⟩⟩⟩⟩
  exact .inl ⟨_,_,(slots_at live toView).mpr ⟨rfl,rfl⟩,.inr
    ⟨_,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩


/-- Public exception creation does not roll back the first byte. -/
theorem partial_public {x y z : Fin 256} {sym : SymbolId} {err : ObjectId}
    (installed : TypedConstructors.Abstract r h)
    (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (target : h.objects dst = some dc) (toView : dc.typedArray = some (fixedTypedArray buf .u8 0 2))
    (source : h.objects src = some (throwingSource x sym))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes [y,z])) (size : b.byteLength = 2)
    (diff : dst ≠ buf) (apart : src ≠ buf) (fresh : h.objects err = none) :
    let changed := Uint8Audit.update backing b [x,z]
    let final := (h.set buf changed).set err (errorCell (r.errorProto (.native .typeError)))
    Runs dispatch h (TypedPublic.publicCall r (lit "set") (.object dst) [.object src])
      final (.error (.thrown (.object err))) ∧
      final.objects buf = some changed := by
  intro changed final
  let entered := WeakConstructors.enter h r fn
  let mid := entered.set buf changed
  have different : buf ≠ err := by
    intro eq
    rw [eq,fresh] at buffer
    contradiction
  have failed : run dispatch (TypedFn.setFromArrayLike r dst (some 0) (.object src))
      entered mid (.error (.fault .typeError)) :=
    partial_error (h := entered) target toView source buffer slot data size diff apart
  rw [run_arrayLike] at failed
  have picked : sourceOps dispatch r dst (some 0) (.object src)
      entered mid (.error (.fault .typeError)) :=
    .inl ⟨entered,throwingSource x sym,⟨_,source,rfl,rfl⟩,failed⟩
  have fail : algorithm dispatch r (.object dst) (.object src) .undefined
      entered mid (.error (.fault .typeError)) :=
    .inl ⟨entered,_,(slots_at (h := entered) target toView).mpr ⟨rfl,rfl⟩,
      .inl ⟨entered,.finite 0,⟨rfl,rfl⟩,.inl ⟨entered,some 0,⟨rfl,rfl⟩,.inr ⟨_,picked,rfl⟩⟩⟩⟩
  have unused : mid.objects err = none :=
    (Heap.get_other _ _ _ _ different.symm).trans fresh
  refine ⟨public_fault (f := mid) (initial := initial) (opts := opts) (host := host) (policy := policy)
    installed (recv := .object dst) (args := [.object src]) link fail unused,?_⟩
  exact (Heap.get_other _ _ _ _ different).trans (Heap.get_set _ _ _)

end Ecma262.Runtime.TypedSet
