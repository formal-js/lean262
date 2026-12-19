module

public import Ecma262.Runtime.ArrayIteration.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ContainerIterators.Array (advance close)
open Enumeration (publish hasDone)
open Memory Sharing

/-- A receiver with a live target uses a new sample on every invocation.
A length conversion can re-enter the same iterator. Even when it has
already cleared the target, advancing writes only the index. -/
theorem active_iff (seen : h.objects o = some source) :
    active δ r g ⟨some o,i,kind⟩ h final out ↔
      (∃ e, sample δ r o source h final (.error e) ∧ out = .error e) ∨
      ∃ m n c it, sample δ r o source h m (.ok n) ∧ m.objects g = some c ∧
        c.arrayIterator = some it ∧
        (if i ≥ n then presentation r .undefined true (close m g c it) final out
        else followed (projected δ r o i kind) (fun v => presentation r v false)
          (advance m g c it i) final out) := by
  simp only [active,read_slot seen]
  constructor
  · rintro (⟨m,n,measure_,step⟩|bad)
    · right
      unfold resume at step
      split at step
      all_goals
        rename_i condition
        rcases step with ⟨_,_,write,next⟩|⟨_,wrote,_⟩
        · obtain ⟨_,_,live,slot,rfl,_⟩ := (modify_iff _).mp write
          exact ⟨m,n,_,_,measure_,live,slot,by simp only [condition,↓reduceIte]; exact next⟩
        · obtain ⟨_,_,_,_,_,eq⟩ := (modify_iff _).mp wrote
          contradiction
    · exact .inl bad
  · rintro (bad|⟨_,_,c,it,measure_,live,slot,step⟩)
    · exact .inr bad
    · refine .inl ⟨_,_,measure_,?_⟩
      unfold resume
      split at step <;> rename_i condition <;> simp only [condition,↓reduceIte]
      all_goals exact .inl ⟨_,_,(modify_iff _).mpr ⟨c,it,live,slot,rfl,rfl⟩,step⟩

theorem value_at (safe : i < 2^53) (spelling : Index.Spelling k i) :
    projected δ r o i .value h final out ↔ Runs δ h (get o k) final out := by
  obtain ⟨_,⟨s,rfl,e⟩,single⟩ := ArraySearch.unique_key safe
  obtain ⟨t,rfl,f⟩ := spelling
  cases (show t = s from Subtype.ext (f.trans e.symm))
  have eq : ArraySearch.keyAt i = success (.str s) := by
    funext a b out
    exact propext (single ..)
  rw [projected,eq,followed_success]
  exact Conventions.method_iff.symm

theorem entries_at (safe : i < 2^53) (spelling : Index.Spelling k i) :
    projected δ r o i .pair h final out ↔
      (∃ e, Runs δ h (get o k) final (.error e) ∧ out = .error e) ∨
      ∃ m v a, Runs δ h (get o k) m (.ok v) ∧ m.objects a = none ∧
        final = ContainerIterators.pairHeap r m a (.number (.ofInt i)) v ∧ out = .ok (.object a) := by
  obtain ⟨_,⟨s,rfl,e⟩,single⟩ := ArraySearch.unique_key safe
  obtain ⟨t,rfl,f⟩ := spelling
  cases (show t = s from Subtype.ext (f.trans e.symm))
  have eq : ArraySearch.keyAt i = success (.str s) := by
    funext a b out
    exact propext (single ..)
  rw [projected,eq,followed_success]
  constructor
  · rintro (⟨m,v,read,generated⟩|⟨_,failed,err⟩)
    · rcases generated with ⟨_,_,⟨_,free,rfl,eq⟩,rfl,ans⟩|⟨_,⟨_,_,_,eq⟩,_⟩
      · cases eq
        exact .inr ⟨_,_,_,Conventions.method_iff.mpr read,free,rfl,ans⟩
      · contradiction
    · exact .inl ⟨_,Conventions.method_iff.mpr failed,err⟩
  · rintro (⟨_,failed,err⟩|⟨m,v,a,read,free,rfl,ans⟩)
    · exact .inr ⟨_,Conventions.method_iff.mp failed,err⟩
    · exact .inl ⟨_,_,Conventions.method_iff.mp read,.inl ⟨_,_,⟨a,free,rfl,rfl⟩,rfl,ans⟩⟩

theorem advance_result (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (seen : h.objects o = some source)
    (length : sample dispatch r o source (enter h r fn) mid (.ok n)) (lt : i < n)
    (saved : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (project : projected dispatch r o i kind (advance mid g latest live i) final (.ok v))
    (space : final.objects id = none) :
    Runs dispatch h (borrowed r (.object g) args)
      {publish r final id v false with contexts := h.contexts} (.ok (.object id)) := by
  refine (public_iff ins link).mpr ⟨_,?_,rfl⟩
  rw [next_slot (h := enter h r fn) (g := g) (c := c) found slot]
  refine (active_iff (h := enter h r fn) (o := o) (source := source) seen).mpr
    (.inr ⟨_,_,_,_,length,saved,current,?_⟩)
  rw [ite_eq_right (Nat.not_le_of_lt lt)]
  exact .inl ⟨_,_,project,_,space,rfl,rfl⟩

theorem stop_result (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (seen : h.objects o = some source)
    (length : sample dispatch r o source (enter h r fn) mid (.ok n)) (ge : n ≤ i)
    (saved : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (space : mid.objects id = none) :
    let last := publish r (close mid g latest live) id .undefined true
    Runs dispatch h (borrowed r (.object g) args)
      {last with contexts := h.contexts} (.ok (.object id)) ∧
    last.objects g = some {latest with arrayIterator := some {live with target := none}} := by
  intro last
  have free : (close mid g latest live).objects id = none :=
    (Heap.get_other _ _ _ _ (ContainerIterators.decidedFresh space saved).symm).trans space
  refine ⟨(public_iff ins link).mpr ⟨last,?_,rfl⟩,ContainerIterators.published free (Heap.get_set ..) ..⟩
  rw [next_slot (h := enter h r fn) (g := g) (c := c) found slot]
  refine (active_iff (h := enter h r fn) (o := o) (source := source) seen).mpr
    (.inr ⟨_,_,_,_,length,saved,current,?_⟩)
  rw [ite_eq_left ge]
  exact ⟨_,free,rfl,rfl⟩

theorem length_fault (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (seen : h.objects o = some source)
    (length : sample dispatch r o source (enter h r fn) mid (.error (.fault fault)))
    (space : mid.objects err = none) :
    Runs dispatch h (borrowed r (.object g) args)
      {mid.set err (errorCell (r.errorProto (.native fault))) with contexts := h.contexts}
      (.error (.thrown (.object err))) := by
  refine (public_iff ins link).mpr ⟨mid,_,.fault fault,?_,⟨_,space,rfl,rfl⟩,rfl⟩
  rw [next_slot (h := enter h r fn) (g := g) (c := c) found slot]
  exact .inl ⟨_,_,⟨_,seen,rfl,rfl⟩,.inr ⟨_,length,rfl⟩⟩

theorem element_throw (ins : Installed r h) (link : Next r h fn)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (seen : h.objects o = some source)
    (length : sample dispatch r o source (enter h r fn) mid (.ok n)) (lt : i < n)
    (saved : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (notKey : kind ≠ .key) (safe : i < 2^53) (text : Index.Spelling k i)
    (thrown : Runs dispatch (advance mid g latest live i) (get o k) final (.error (.thrown v))) :
    Runs dispatch h (borrowed r (.object g) args) {final with contexts := h.contexts}
      (.error (.thrown v)) := by
  refine (public_iff ins link).mpr ⟨final,final,.thrown v,?_,⟨rfl,rfl⟩,rfl⟩
  rw [next_slot (h := enter h r fn) (g := g) (c := c) found slot]
  refine (active_iff (h := enter h r fn) (o := o) (source := source) seen).mpr
    (.inr ⟨_,_,_,_,length,saved,current,?_⟩)
  rw [ite_eq_right (Nat.not_le_of_lt lt)]
  refine .inr ⟨_,?_,rfl⟩
  cases kind with
  | key => contradiction
  | value => exact (value_at safe text).mpr thrown
  | pair => exact (entries_at safe text).mpr (.inl ⟨_,thrown,rfl⟩)

/-- A completed iterator stays completed across an arbitrary number
of further method calls. Result objects remain fresh and do not change
the prototype, its method, or any older identity. -/
theorem again (ins : Installed r h) (seen : h.objects g = some c)
    (slot : c.arrayIterator = some it) (done : it.target = none)
    (space : h.objects id = none) :
    let f := publish r h id .undefined true
    Runs dispatch h (borrowed r (.object g) args) f (.ok (.object id)) ∧
    Installed r f ∧ f.objects g = some c ∧ f.objects id = some (hasDone r .undefined true) ∧
    (∀ j, h.objects j ≠ none → f.objects j = h.objects j) := by
  intro f
  have kept (j : ObjectId) (known : h.objects j ≠ none) : f.objects j = h.objects j := by
    cases eq : h.objects j with
    | none => contradiction
    | some => exact ContainerIterators.published space eq _ _ _
  exact ⟨(completed ins seen slot done).mpr ⟨_,space,rfl,rfl⟩,ins.after kept,
    ContainerIterators.published space seen _ _ _,Heap.get_set ..,kept⟩

/-- ValidateTypedArrayBounds checks a newly sampled size even for keys.
The validation step can add a read event but does not change any object
identity, descriptor or internal slot, even on TypeError. -/
theorem typed_frame {view : TypedArraySlots} {backing : Cell} {b : BufferSlots}
    (found : h.objects o = some source) (kind : source.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (step : sample δ r o source h final out) :
    final.objects = h.objects ∧ (final = h ∨
      ∃ j bytes, bytes.length = 8 ∧ final = DataBlocks.emit h [lengthRead j .sc bytes]) := by
  rw [typed found kind seen slot] at step
  split at step
  · exact ⟨by rw [step.1],.inl step.1⟩
  · rcases step with ⟨m,n,read,bounds⟩|⟨e,err,_⟩
    · have same : final = m := by unfold checked at bounds; split at bounds <;> exact bounds.1
      rw [same]
      exact ViewConstructors.length_frame read
    · change Runs δ h (arrayBufferByteLength view.buffer .sc) final (.error e) at err
      unfold arrayBufferByteLength at err
      simp only [Bind.bind,BufferConstructors.read_slots seen slot] at err
      split at err
      · rcases Conventions.question_iff.mp err with ⟨_,block,resolve,tail⟩|⟨_,bad,_⟩
        · obtain ⟨_,_,_,_⟩ := EnvironmentRecords.issued resolve
          cases block with
          | packed =>
            obtain ⟨_,_,invalid,_⟩ := Conventions.steps_iff.mp tail
            exact False.elim (EnvironmentRecords.no_required invalid)
          | shared a size =>
            change Runs δ _ (Program.bind (Program.bind (DataBlocks.rangeTest (.shared a size) 0 8)
              (fun _ => Program.issue (.recordRead ⟨a,0,8⟩ true true))) _) _ _ at tail
            unfold DataBlocks.rangeTest at tail
            split at tail
            · obtain ⟨_,_,invalid,_⟩ := Conventions.steps_iff.mp tail
              obtain ⟨_,_,bad,_⟩ := Conventions.steps_iff.mp invalid
              exact False.elim (EnvironmentRecords.no_required bad)
            cases tail with
            | step record post =>
              obtain ⟨bs,width,rfl,rfl⟩ := DataBlocks.evidence record
              cases post with
              | step agent stop =>
                obtain ⟨rfl,rfl⟩ := Sharing.local_step agent
                change Runs _ _ (decodeLength bs _) _ _ at stop
                rw [Sharing.decode bs _ width] at stop
                cases stop
        · obtain ⟨_,_,_,eq⟩ := EnvironmentRecords.issued bad
          cases eq
      · cases err

end Ecma262.Runtime.ArrayIteration
