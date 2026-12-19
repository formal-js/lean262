import Ecma262.Runtime.ArrayIteration
import Checks.ArraySearch

namespace Checks.ArrayIteration
open Ecma262 Runtime RealmLayout RealmStages Runtime.ArrayIteration
open StandardConstructors.Generic (iterCell)
open WeakConstructors (enter)
open Enumeration (publish hasDone)
open ContainerIterators.Array (advance close)
open ContainerIterators (decidedFresh published)
open Checks.ArraySearch (sparse)
open Collections (IterKind)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err buffer : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem baseline (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    let d := ecmaDispatch r opts host policy
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Installed r b.heap ∧ Flatten.Installed r b.heap ∧
      (∀ kind, Runs d b.heap (Flatten.publicCall r (name kind) (.object r.arrayProto) [])
        (b.heap.set ⟨b.next⟩ (iterCell r r.arrayProto kind)) (.ok (.object ⟨b.next⟩))) ∧
      Runs d b.heap (symbolCall r (.object r.arrayProto) [])
        (b.heap.set ⟨b.next⟩ (iterCell r r.arrayProto .value)) (.ok (.object ⟨b.next⟩)) ∧
      Runs d b.heap (borrowed r (.object r.arrayIteratorProto) [])
        (b.heap.set ⟨b.next⟩ (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object ⟨b.next⟩))) := by
  intro r d
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have ins : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  have array : Flatten.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  have free := boot.free ⟨b.next⟩ (Nat.le_refl _)
  refine ⟨_,_,boot,ins,array,fun _ => (object_iff array).mpr ⟨_,free,rfl,rfl⟩,
    (alias_iff array).mpr ((object_iff array).mpr ⟨_,free,rfl,rfl⟩),?_⟩
  obtain ⟨c,found,_,_,_,_,_,_,slot,_⟩ := ins.prototype
  exact wrong ins ⟨_,found,slot⟩ free

/-- Creation via the symbol alias, inherited next lookup, Get on a hole
and publication of an actual {value: undefined, done: false} object. -/
theorem sparse_value (array : Flatten.Installed r h) (ins : Installed r h)
    (seen : h.objects o = some (sparse 1)) (free : h.objects g = none)
    (space : h.objects id = none) (distinct : id ≠ g) :
    ∃ made last, Runs dispatch h (symbolCall r (.object o) []) made (.ok (.object g)) ∧
      Runs dispatch made (invokeValue r (.object g) (key "next") args) last (.ok (.object id)) ∧
      last.objects id = some (hasDone r .undefined false) ∧
      last.objects g = some {(iterCell r o .value) with arrayIterator := some ⟨some o,1,.value⟩} := by
  let made := h.set g (iterCell r o .value)
  have ins' := ins.fresh free (iterCell r o .value)
  obtain ⟨f,link⟩ := ins'.next
  let start := enter made r f
  let advanced := advance start g (iterCell r o .value) ⟨some o,0,.value⟩ 0
  let last := publish r advanced id .undefined false
  have sep := decidedFresh free seen
  have found : start.objects o = some (sparse 1) :=
    (Heap.get_other _ _ _ _ sep).trans seen
  have after : advanced.objects o = some (sparse 1) :=
    (Heap.get_other _ _ _ _ sep).trans found
  have fresh : advanced.objects id = none :=
    (Heap.get_other start g id _ distinct).trans ((Heap.get_other h g id _ distinct).trans space)
  have len : sample dispatch r o (sparse 1) start start (.ok 1) := by
    rw [generic rfl]
    exact .inl ⟨_,.number (.ofInt 1),Conventions.method_iff.mp
      (ProxyAudit.exact_data (k := lengthKey) found (by
        simp [ecmaDispatch,runtimeDispatch,objectDispatch,sparse,arrayBody,ordinaryBody])
        (array_new_length none 1) (.object o)).run,
      .inl ⟨_,.finite 1,⟨rfl,rfl⟩,rfl,rfl⟩⟩
  have read : Runs dispatch advanced (get o (key "0")) advanced (.ok .undefined) :=
    (Checks.ArraySearch.empty_slot after (by decide)).1
  refine ⟨made,{last with contexts := h.contexts},
    (alias_iff array).mpr ((object_iff array).mpr ⟨_,free,rfl,rfl⟩),
    (first ins' (Heap.get_set ..) link).mpr ⟨last,?_,rfl⟩,
    Heap.get_set ..,published fresh (Heap.get_set ..) _ _ _⟩
  exact (active_iff found).mpr (.inr ⟨start,1,_,_,len,
    Heap.get_set h g (iterCell r o .value),rfl,
    .inl ⟨advanced,_,(value_at (by decide) Checks.ArraySearch.spelling_zero).mpr read,
      _,fresh,rfl,rfl⟩⟩)

/-- A fixed-size view whose backing store has shrunk below its end
throws before index comparison. The target does not become exhausted,
even when the saved index is already past the shrunken length. -/
def fixed (buf : ObjectId) : TypedArraySlots := ⟨buf,.i16,2,some 4,some 2⟩
def small : BufferSlots :=
  {data := some (.localBytes [0,0,0,0]),byteLength := 4,maxByteLength := some 8}

theorem shrunk (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (seen : h.objects o = some source) (typed : source.typedArray = some (fixed buffer))
    (back : h.objects buffer = some latest) (data : latest.buffer = some small)
    (space : h.objects err = none) :
    let last := h.set err (errorCell (r.errorProto (.native .typeError)))
    Runs dispatch h (borrowed r (.object g) args) last (.error (.thrown (.object err))) ∧
    last.objects g = some c := by
  intro last
  refine ⟨length_fault (mid := enter h r fn) (fault := .typeError)
    ins link found slot seen ?_ space,(Heap.get_other _ _ _ _ (decidedFresh space found)).trans found⟩
  rw [Runtime.ArrayIteration.fixed (h := enter h r fn) (o := o) (source := source)
    seen typed back data rfl]
  exact ⟨rfl,rfl⟩

def auto (buf : ObjectId) : TypedArraySlots := ⟨buf,.i16,2,none,none⟩

/-- Tracking lengths count whole elements only. A byte left over at the
end of this five-byte buffer contributes no partial element. -/
theorem tracking (seen : h.objects o = some source)
    (typed : source.typedArray = some (auto buffer))
    (back : h.objects buffer = some latest)
    (data : latest.buffer = some {data := some (.localBytes [0,1,2,3,4]),byteLength := 5,maxByteLength := some 8}) :
    sample δ r o source h final out ↔ final = h ∧ out = .ok 1 := by
  rw [Runtime.ArrayIteration.fixed seen typed back data rfl]
  simp [Runtime.ArrayIteration.checked,TypedWitness.outOfBounds,TypedWitness.length,BufferSlots.detached,auto,Buffer.Element.size,ReferenceRecords.success]

/-- A growable shared length read uses the agent's endianness. This
proves the exact local event and does not assert that arbitrary byte
choices are admitted by a complete execution. -/
theorem shared_capacity (msg : Sharing.Payload) (block : Nat)
    (seen : h.objects o = some source) (typed : source.typedArray = some (auto buffer))
    (available : msg.Available h buffer) (grow : msg.lengthBlock = some block) :
    let encoded := encodeLength 8 δ.host.agent.littleEndian
    sample δ r o source h (DataBlocks.emit h [Sharing.lengthRead block .sc encoded]) (.ok 3) := by
  intro encoded
  refine (Runtime.ArrayIteration.shared seen typed available grow).mpr ⟨encoded,?_,?_⟩
  · rw [show encoded = _ from Sharing.encode _ (n := 8) (by decide),
      Buffer.endian_length,Buffer.pack_size]
  · have exactSize : Buffer.unpack (Buffer.endian δ.host.agent.littleEndian encoded) = 8 := by
      unfold encoded
      rw [Sharing.encode _ (by decide),Buffer.decode_packed _ _ _ (by decide)]
    simp [exactSize,Runtime.ArrayIteration.checked,TypedWitness.outOfBounds,TypedWitness.length,auto,Buffer.Element.size,ReferenceRecords.success]

theorem primitive_wrong_brand (ins : Installed r h) (space : h.objects err = none) :
    Runs dispatch h (borrowed r .undefined args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  wrong ins trivial space


theorem next_twice_after_done (ins : Installed r h) (seen : h.objects g = some c)
    (slot : c.arrayIterator = some it) (done : it.target = none)
    (free : h.objects id = none) (free' : h.objects pairId = none) (apart : pairId ≠ id) :
    ∃ m z, Runs dispatch h (borrowed r (.object g) []) m (.ok (.object id)) ∧
      Runs dispatch m (borrowed r (.object g) args) z (.ok (.object pairId)) ∧
      z.objects id = some (hasDone r .undefined true) ∧
      z.objects pairId = some (hasDone r .undefined true) ∧ z.objects g = some c := by
  obtain ⟨one,ins',still,first,_⟩ := again (initial := initial) (opts := opts)
    (host := host) (policy := policy) (args := []) ins seen slot done free
  have space : (publish r h id .undefined true).objects pairId = none := by
    simp [publish,Heap.set,apart,free']
  obtain ⟨two,_,live,second,kept⟩ := again (initial := initial) (opts := opts)
    (host := host) (policy := policy) (args := args) ins' still slot done space
  exact ⟨_,_,one,two,(kept id (by simp [first])).trans first,second,live⟩

/-- A length getter can recursively exhaust this very iterator. The
outer invocation still produces its saved key and writes only its
next-index slot. The target remains absent even if the length grew. -/
theorem reentered (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,.key⟩)
    (seen : h.objects o = some source) (untyped : source.typedArray = none)
    (read : RegExpReplaceAudit.readLength dispatch r o lengthKey (enter h r fn) mid (.ok n))
    (lt : i < n) (atEnd : mid.objects g = some latest)
    (exhausted : latest.arrayIterator = some ⟨none,len,.key⟩) (space : mid.objects id = none) :
    ∃ last, Runs dispatch h (borrowed r (.object g) args) last (.ok (.object id)) ∧
      last.objects g = some {latest with arrayIterator := some ⟨none,i+1,.key⟩} ∧
      last.objects id = some (hasDone r (.number (.ofInt i)) false) ∧
      Index.At (.ofInt i) i := by
  let post := advance mid g latest ⟨none,len,.key⟩ i
  have fresh : post.objects id = none :=
    (Heap.get_other _ _ _ _ (decidedFresh space atEnd).symm).trans space
  have size : sample dispatch r o source (enter h r fn) mid (.ok n) := by
    rw [generic untyped]; exact read
  have safe := Nat.lt_trans lt (Runtime.ArrayIteration.generic_bound untyped size)
  refine ⟨_,advance_result (final := post) (v := .number (.ofInt i)) ins link found slot seen size lt
    atEnd exhausted ⟨rfl,rfl⟩ fresh,?_,Heap.get_set ..,Index.at_ofInt _ safe⟩
  exact published fresh (Heap.get_set ..) _ _ _

theorem sparse_entry (ins : Installed r h) (link : Next r h fn)
    (seen : h.objects o = some (sparse 1))
    (iter : h.objects g = some (iterCell r o .pair)) (sep : o ≠ g)
    (free : h.objects id = none) (pairSpace : h.objects pairId = none) (distinct : id ≠ pairId) :
    ∃ last, Runs dispatch h (borrowed r (.object g) args) last (.ok (.object id)) ∧
      last.objects id = some (hasDone r (.object pairId) false) ∧
      last.objects pairId = some (ContainerIterators.pairCell r (.number .zero) .undefined) ∧
      StandardConstructors.Array.Contents r.arrayProto 2 [.number .zero,.undefined]
        (ContainerIterators.pairCell r (.number .zero) .undefined) := by
  let start := enter h r fn
  let advanced := advance start g (iterCell r o .pair) ⟨some o,0,.pair⟩ 0
  let made := ContainerIterators.pairHeap r advanced pairId (.number .zero) .undefined
  have after : advanced.objects o = some (sparse 1) :=
    (Heap.get_other start _ o _ sep).trans seen
  have available : advanced.objects pairId = none :=
    (Heap.get_other start _ _ _ (decidedFresh pairSpace iter).symm).trans pairSpace
  have available' : advanced.objects id = none :=
    (Heap.get_other start _ _ _ (decidedFresh free iter).symm).trans free
  have space : made.objects id = none := by
    simp [made,ContainerIterators.pairHeap,Heap.set,distinct,available']
  have len : sample dispatch r o (sparse 1) start start (.ok 1) := by
    rw [← measured]
    exact ContainerIterators.Array.measured r seen (Invariants.new_array none 1 (by decide))
      (ArrayInstances.shape_at (Invariants.new_array none 1 (by decide))
        (x := true) ⟨by decide,array_new_length none 1⟩)
  have got : Runs dispatch advanced (get o (key "0")) advanced (.ok .undefined) :=
    (Checks.ArraySearch.empty_slot after (by decide)).1
  have produced : projected dispatch r o 0 .pair advanced made (.ok (.object pairId)) :=
    (entries_at (by decide) Checks.ArraySearch.spelling_zero).mpr
      (.inr ⟨_,_,_,got,available,rfl,rfl⟩)
  exact ⟨_,advance_result ins link iter rfl seen len (by decide) iter rfl produced space,
    Heap.get_set ..,published space (Heap.get_set ..) _ _ _,
    (ContainerIterators.pair (TemplateAudit.ecma initial opts host policy) available r
      (.number .zero) .undefined).2⟩

end Checks.ArrayIteration
