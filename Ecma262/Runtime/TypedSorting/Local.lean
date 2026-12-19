module

public import Ecma262.Runtime.TypedSorting.Comparison
public import Ecma262.Runtime.TypedConstructorsStore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords Buffer TypedConstructors
open Ecma262.Runtime.Sort (Permutation Stable permute)
open Memory (Bytes)
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

variable {δ : Dispatch} {r realm initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h : Heap} {o b : ObjectId} {e : Element} {xs : Bytes}
  {n i k : Nat} {items : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The bytes of an element are decoded using the actual agent's
endianness. Each occurrence refers to its source byte interval. -/
def Decoded (agent : AgentSettings) (e : Element) (xs : Bytes) (i : Nat) (v : Value) :=
  ∃ h, v = typedValue (rawBytesToNumeric e ((xs.drop (i * e.size)).take e.size)
    agent.littleEndian h)

def Fits (e : Element) (v : Value) := ∃ num, e.compatible num ∧ v = typedValue num

theorem Decoded.fits (data : Decoded agent e xs i v) : Fits e v := by
  obtain ⟨h,rfl⟩ := data
  exact ⟨_,decoded_compatible e _ agent.littleEndian h,rfl⟩

theorem uniform (valid : ∀ v ∈ items, Fits e v) : Uniform items := by
  intro x hx y hy
  obtain ⟨m,hm,rfl⟩ := valid x hx
  obtain ⟨p,hp,rfl⟩ := valid y hy
  cases m <;> cases p <;> simp only [Element.compatible] at hm hp
  all_goals first | exact .inl ⟨_,_,rfl,rfl⟩ | exact .inr ⟨_,_,rfl,rfl⟩ | grind

private theorem read (data : Local h r e o b n xs) (small : n < 2^53) (inside : i < n) :
    ∃ v, ArraySorting.fetch dispatch o .readThrough i h h (.ok (some v)) ∧
      Decoded host.agent e xs i v := by
  have fit := data.fits inside
  have len : ((xs.drop (i*e.size)).take e.size).length = e.size := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have lt : i < 2^53 := by omega
  obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt i) decimal
  let v := typedValue (rawBytesToNumeric e _ host.agent.littleEndian len)
  let choice : NumericText.Choice := fun _ _ => false
  have key : Index.IntegerIndex choice (.str s) i :=
    (Index.integer_iff _ _ _).mpr ⟨⟨s,rfl,Index.ofInt_digits i lt fmt⟩,lt⟩
  obtain ⟨parse,idx⟩ := index key (currentRealm h initial) dispatch h
  have get : Runs dispatch h (invoke o (.get (.str s) (.object o))) h (.ok v) := by
    apply (StringInstances.invoke_iff data.view
      (p := typedGet (currentRealm h initial) o (.str s) (.object o)) rfl).mpr
    exact Runs.bind_normal parse (data.read idx inside rfl len)
  refine ⟨v,?_,len,rfl⟩
  unfold ArraySorting.fetch
  refine .inl ⟨_,_,⟨rfl,s,fmt,rfl⟩,?_⟩
  exact .inl ⟨_,_,by rw [← run_invoke]; exact get,rfl,rfl⟩

theorem read_all (data : Local h r e o b n xs) (small : n < 2^53) (room : i+k ≤ n) :
    ∃ items, ArraySorting.Reads dispatch o .readThrough i k h h items ∧
      ∀ j v, items[j]? = some v → Decoded host.agent e xs (i+j) v := by
  induction k generalizing i with
  | zero => exact ⟨[],.nil,by simp⟩
  | succ k ih =>
    obtain ⟨v,run,here⟩ := read (initial := initial) (opts := opts) (policy := policy) (host := host)
      data small (i := i) (by omega)
    obtain ⟨tail,rest,more⟩ := ih (i := i+1) (by omega)
    refine ⟨v::tail,.cons run rest,?_⟩
    intro j y pos
    cases j with
    | zero => cases pos; exact here
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact more _ _ pos

/-- Each write uses the specified numeric-to-raw byte operation.
This also retains the agent's permitted encoding of a NaN. -/
inductive Encoded (agent : AgentSettings) (e : Element) : List Value → Bytes → Prop
  | nil : Encoded agent e [] []
  | cons {num : Numeric} {values : List Value} {bytes : Bytes}
      (typeOK : e.compatible num) (more : Encoded agent e values bytes) :
      Encoded agent e (typedValue num :: values)
        (numericToRawBytes agent.nan 0 e num agent.littleEndian typeOK ++ bytes)

def writeFrom (r : Realm) (o : ObjectId) (i : Nat) (items : List Value) :
    Program Value := do
  for (v,k) in items.zipIdx i do TypedFn.setElement r o k v
  return .object o

theorem write_cons (r : Realm) (o : ObjectId) (i : Nat) (v : Value) (vs : List Value) :
    writeFrom r o i (v::vs) =
      Program.bind (typedArraySetElement r o (Number.ofInt i) v) (fun _ => writeFrom r o (i+1) vs) := by
  simp only [writeFrom,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

private theorem write_from (data : Local h r e o b n xs) (small : n < 2^53)
    (room : i+items.length = n) (fits : ∀ v ∈ items, Fits e v) :
    ∃ z ys, Runs δ h (writeFrom realm o i items) z (.ok (.object o)) ∧
      Local z r e o b n (xs.take (i*e.size) ++ ys) ∧ Encoded δ.host.agent e items ys ∧
      ∀ a, a ≠ b → z.objects a = h.objects a := by
  induction items generalizing h xs i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at room
    subst i
    refine ⟨h,[],.done,?_,.nil,fun _ _ => rfl⟩
    rw [List.append_nil,Nat.mul_comm,← data.count,List.take_length]
    exact data
  | cons v vs ih =>
    rw [write_cons]
    obtain ⟨num,good,rfl⟩ := fits v (.head _)
    have inside : i < n := by simp only [List.length_cons] at room; omega
    have idx := (Index.typed_index_iff _ _).mpr (Index.at_ofInt i (by omega))
    let agent := δ.host.agent
    let raw := numericToRawBytes agent.nan 0 e num agent.littleEndian good
    let bs := replaceBytes xs (i * e.size) raw
    let updated := h.set b (localBuffer r e n bs)
    have count : raw.length = e.size := raw_size ..
    have fit : i * e.size + raw.length ≤ xs.length := count.symm ▸ data.fits inside
    have now : Local updated r e o b n bs := by
      refine ⟨data.distinct,?_,Heap.get_set ..,(DataBlocks.replace_length fit).trans data.count⟩
      rw [show updated = _ from rfl,Heap.get_other _ _ _ _ data.distinct,data.view]
    obtain ⟨z,ys,finish,ready,encoded,frame⟩ := ih (i := i+1) now
      (by simp only [List.length_cons] at room; omega) (fun w mem => fits _ (.tail _ mem))
    have earlier : bs.take ((i+1)*e.size) = xs.take (i*e.size) ++ raw := by
      have len : (xs.take (i*e.size) ++ raw).length = (i+1)*e.size := by
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega),count,Nat.succ_mul]
      unfold bs replaceBytes
      rw [← len,List.take_left]
    rw [earlier,List.append_assoc] at ready
    exact ⟨z,raw ++ ys,Runs.bind_normal (data.write idx inside good realm) finish,ready,
      .cons good encoded,fun a ne => (frame a ne).trans (Heap.get_other _ _ _ _ ne)⟩

theorem write_all (data : Local h r e o b n xs) (small : n < 2^53)
    (room : items.length = n) (fits : ∀ v ∈ items, Fits e v) :
    ∃ z ys, Runs δ h (TypedFn.writeList realm o items) z (.ok (.object o)) ∧
      Local z r e o b n ys ∧ Encoded δ.host.agent e items ys ∧
      ∀ a, a ≠ b → z.objects a = h.objects a := by
  obtain ⟨z,ys,finish,ready,encoded,frame⟩ :=
    write_from (δ := δ) (realm := realm) (i := 0) data small (by omega) fits
  exact ⟨_,_,finish,by simpa using ready,encoded,frame⟩

theorem permute_fits (fit : ∀ v ∈ items, Fits e v) (π : Permutation items.length) :
    ∀ v ∈ permute items π, Fits e v := by
  intro v mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact fit _ (items.get_mem _)

theorem validate_local (data : Local h r e o b n xs) :
    Runs δ h (validateTypedArray (.object o) .sc) h
      (.ok ⟨o,fixedTypedArray b e 0 n,some (e.size*n)⟩) := by
  refine .step (.read data.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,BufferConstructors.filled]
  refine .step .resolve (.step (.read data.backing) ?_)
  simp only [Program.bind,localBuffer,BufferConstructors.filled]
  refine .step .resolve ?_
  have bounds :
      (TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size * n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  simp only [Program.bind,BufferSlots.growable,BufferSlots.detached,Option.isNone_some,
    BufferSlots.isShared,Bool.false_eq_true,Bool.false_and,ite_false,pure,Program.done,bounds]
  exact .done

private theorem prepare_local (data : Local h r e o b n xs) :
    Runs δ h (TypedFn.prepareSort realm .inPlace (.object o) .undefined)
      h (.ok ⟨o,n,o⟩) := by
  change run δ _ _ _ _
  simp only [TypedFn.prepareSort,ne_eq,not_true_eq_false,ite_false,Bind.bind,pure,
    run_bind]
  exact .inl ⟨_,_,validate_local data,.done⟩

local notation "sortedDispatch" => ecmaDispatch initial opts host (some StableSort.policy)

/-- Construct an actual end-to-end run on the bytes of any fixed local
view, including repeated values, all NaN encodings and both byte orders.
The result byte vector is exactly the encoding of the sorted values. -/
theorem local_default (data : Local h r e o b n xs) (small : n < 2^53) (realm : Realm) :
    ∃ z ys items π,
      Runs sortedDispatch h (sortBuiltin realm true false (.object o) .undefined)
        z (.ok (.object o)) ∧
      Local z r e o b n ys ∧ items.length = n ∧
      (∀ j v, items[j]? = some v → Decoded host.agent e xs j v) ∧
      Stable items table π ∧ Encoded host.agent e (permute items π) ys := by
  obtain ⟨items,reads,decoded⟩ := read_all (host := host) (initial := initial) (opts := opts)
    (policy := some StableSort.policy) data small (i := 0) (k := n) (by simp)
  simp only [Nat.zero_add] at decoded
  have count := reads.length.2 rfl
  have fit : ∀ v ∈ items, Fits e v := by
    intro v mem
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
    exact (decoded i v here).fits
  obtain ⟨π,comparisons,ordered⟩ := concrete_complete (δ := sortedDispatch) (o := o)
    (start := h) (r := realm) (uniform fit)
  obtain ⟨z,ys,finish,last,encoded,_⟩ := write_all (δ := sortedDispatch) (realm := realm) data small
    ((Sort.permute_length items π).trans count) (permute_fits fit π)
  refine ⟨z,ys,items,π,?_,last,count,decoded,ordered,encoded⟩
  apply (SortDispatch.Admissible.sortBuiltin_iff (δ := sortedDispatch)
    (StableSort.admissible rfl) realm true false (.object o) .undefined).mpr
  exact TypedFn.SortEvaluation.write (prepare_local data)
    (.sorted (ArraySorting.collect_ok.mpr reads) (compared_iff.mpr comparisons)) finish

end Ecma262.Runtime.TypedSorting
