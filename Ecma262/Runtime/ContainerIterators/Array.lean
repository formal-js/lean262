module

public import Ecma262.Runtime.ContainerIterators.Step

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ContainerIterators.Array
open Collections
open Enumeration (publish hasDone)
open StandardConstructors.Generic (iterCell pushed lift)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h f mid : Heap} {o g fn id : ObjectId} {c source : Cell}
    {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {kind : IterKind} {i n : Nat} {out : Outcome Value}

theorem create (method : Installed h fn r (.arrayIter kind))
    (free : h.objects g = none) (o : ObjectId) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args)
      (h.set g (iterCell r o kind)) (.ok (.object g)) ∧
      (h.set g (iterCell r o kind)).objects g =
        some {base := Ordinary.create (some r.arrayIteratorProto),arrayIterator := some ⟨some o,0,kind⟩} := by
  obtain ⟨m,found,realm,code,yes⟩ := method.live
  refine ⟨lift (final := (pushed r h fn).set g (iterCell r o kind)) found realm code yes ?_,
    h.get_set _ _⟩
  exact StandardConstructors.Generic.iterators (h := pushed r h fn) r o kind free

theorem coercion (r : Realm) (v : Value) (kind : IterKind) :
    ReferenceRecords.run δ (arrayIter r v kind) =
      ReferenceRecords.followed (ReferenceRecords.objectFor r v) (fun o =>
        ReferenceRecords.followed (ReferenceRecords.allocate (iterCell r o kind)) (fun g =>
          ReferenceRecords.success (.object g))) := by
  simp only [arrayIter,createArrayIterator,Bind.bind,ReferenceRecords.run_bind,
    ReferenceRecords.run_object,ReferenceRecords.run_alloc,
    show @pure Program _ Value = @Program.done Value from rfl,ReferenceRecords.run_done]
  rfl

def measure (r : Realm) (o : ObjectId) (target : Cell) : Program Nat :=
  if target.typedArray.isSome then do
    pure (← validateTypedArrayBounds o .sc).length
  else lengthOfArrayLike r o

def project (r : Realm) (o : ObjectId) (i : Nat) : IterKind → Program Value
  | .key => .done (.number (Number.ofInt i))
  | .value => do get o (← indexKey i)
  | .pair => do
    let v ← get o (← indexKey i)
    return .object (← createArrayFromList r [.number (Number.ofInt i),v])

def endResult (r : Realm) : Program Value := do
  return .object (← createIterResultObject r .undefined true)

def rest (r : Realm) (g o : ObjectId) (i : Nat) (kind : IterKind) (n : Nat) : Program Value := do
  if i ≥ n then
    updateArrayIterator g (fun live => {live with target := none})
    return ← endResult r
  updateArrayIterator g (fun live => {live with index := i+1})
  let v ← project r o i kind
  return .object (← createIterResultObject r v false)

private theorem readAt {k : Cell → Program α} {ans : Outcome α} (present : h.objects o = some c) :
    Runs δ h (Program.bind (read o) k) f ans ↔ Runs δ h (k c) f ans := by
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,one,tail⟩|⟨_,one,_⟩) <;>
      obtain ⟨_,found,rfl,eq⟩ := EnvironmentRecords.issued one <;> cases eq
    cases Option.some.inj (found.symm.trans present)
    exact tail
  · exact fun work => .inl ⟨_,_,.step (.read present) .done,work⟩

theorem completed_iff {it : ArrayIterator} (found : h.objects g = some c)
    (slot : c.arrayIterator = some it) (empty : it.target = none) :
    Runs δ h (arrayIteratorNext r (.object g)) f out ↔ Runs δ h (endResult r) f out := by
  unfold arrayIteratorNext
  simp only [requireObject,Bind.bind]
  change Runs δ h (Program.bind (read g) _) f out ↔ _
  rw [readAt found];simp only [slot,empty]
  rfl

/-- The measurement is effectful, including ValidateTypedArrayBounds in
sequentially consistent order. The index and kind used after it are the
ones saved *before* the length lookup. -/
theorem active_iff (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,i,kind⟩) (present : h.objects o = some source) :
    Runs δ h (arrayIteratorNext r (.object g)) f out ↔
      ((∃ mid n, Runs δ h (measure r o source) mid (.ok n) ∧ Runs δ mid (rest r g o i kind n) f out) ∨
        ∃ e, Runs δ h (measure r o source) f (.error e) ∧ out = .error e) := by
  rw [← Conventions.question_iff]
  unfold arrayIteratorNext
  simp only [requireObject,Bind.bind]
  change Runs δ h (Program.bind (read g) _) f out ↔ _
  rw [readAt found,slot]
  change Runs δ h (Program.bind (read o) _) f out ↔ _
  rw [readAt present]
  change _ ↔ Runs δ h (Program.bind (measure r o source) (fun len => rest r g o i kind len)) f out
  unfold rest endResult
  cases kind <;> cases eq : source.typedArray.isSome <;>
    simp only [measure,eq,ite_true,ite_false,Bool.false_eq_true,project,Bind.bind,
      Program.bind_assoc] <;> rfl

variable {latest : Cell} {live : ArrayIterator} {args : List Value} {v : Value} {e : Abrupt}

def advance (h : Heap) (g : ObjectId) (c : Cell) (live : ArrayIterator) (i : Nat) :=
  h.set g {c with arrayIterator := some {live with index := i+1}}

def close (h : Heap) (g : ObjectId) (c : Cell) (live : ArrayIterator) :=
  h.set g {c with arrayIterator := some {live with target := none}}

private theorem update (present : h.objects g = some latest) (slot : latest.arrayIterator = some live)
    (change : ArrayIterator → ArrayIterator) :
    Runs δ h (updateArrayIterator g change) (h.set g {latest with arrayIterator := some (change live)})
      (.ok ()) := by
  refine .step (.read present) ?_
  simp only [Program.bind,slot]
  exact .step (.write present) .done

theorem advance_iff (present : h.objects g = some latest) (slot : latest.arrayIterator = some live)
    (lt : i < n) :
    Runs δ h (rest r g o i kind n) f out ↔
      Runs δ (advance h g latest live i) (Program.bind (project r o i kind) (fun value => do
        return .object (← createIterResultObject r value false))) f out := by
  unfold rest
  rw [ite_eq_right (Nat.not_le.mpr lt)]
  unfold updateArrayIterator
  simp only [Bind.bind,Program.bind_assoc]
  rw [readAt present]
  simp only [slot]
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,one,tail⟩|⟨_,one,_⟩) <;>
      change ReferenceRecords.run δ (write g _) _ _ _ at one <;>
      rw [ReferenceRecords.run_write] at one <;> obtain ⟨_,rfl,eq⟩ := one <;> cases eq
    exact tail
  · exact fun work => .inl ⟨_,_,.step (.write present) .done,work⟩

/-- The public next method advances before Get. In particular a getter
that calls next recursively observes the incremented index. A recursive
length getter can already have cleared the target, which stays clear. -/
theorem yield (method : Installed h fn r .arrayNext) (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,i,kind⟩) (present : h.objects o = some source)
    (length : Runs (ecmaDispatch caller opts host policy) (pushed r h fn) (measure r o source) mid (.ok n))
    (lt : i < n) (seen : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (read : Runs (ecmaDispatch caller opts host policy) (advance mid g latest live i)
      (project r o i kind) f (.ok v)) (free : f.objects id = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      {publish r f id v false with contexts := h.contexts} (.ok (.object id)) := by
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  refine lift (final := publish r f id v false) installed realm code yes ?_
  refine (active_iff (h := pushed r h fn) found slot present).mpr (.inl ⟨mid,n,length,?_⟩)
  rw [advance_iff seen current lt]
  exact read.bind_normal (Runs.bind_normal (result caller opts host policy free r v false) .done)

theorem thrown_element (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,i,kind⟩) (present : h.objects o = some source)
    (length : Runs δ h (measure r o source) mid (.ok n)) (lt : i < n)
    (seen : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (failed : Runs δ (advance mid g latest live i) (project r o i kind) f (.error e)) :
    Runs δ h (arrayIteratorNext r (.object g)) f (.error e) := by
  refine (active_iff found slot present).mpr (.inl ⟨mid,n,length,?_⟩)
  rw [advance_iff seen current lt]
  exact failed.bind_abrupt

theorem thrown_length (found : h.objects g = some c)
    (slot : c.arrayIterator = some ⟨some o,i,kind⟩) (present : h.objects o = some source)
    (failed : Runs δ h (measure r o source) f (.error e)) :
    Runs δ h (arrayIteratorNext r (.object g)) f (.error e) :=
  (active_iff found slot present).mpr (.inr ⟨_,failed,rfl⟩)

theorem exhausted (method : Installed h fn r .arrayNext)
    (found : h.objects g = some c) (slot : c.arrayIterator = some ⟨some o,i,kind⟩)
    (present : h.objects o = some source)
    (length : Runs (ecmaDispatch caller opts host policy) (pushed r h fn) (measure r o source) mid (.ok n))
    (ge : n ≤ i) (seen : mid.objects g = some latest) (current : latest.arrayIterator = some live)
    (free : mid.objects id = none) (args : List Value) :
    let f := publish r (close mid g latest live) id .undefined true
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      {f with contexts := h.contexts} (.ok (.object id)) ∧
    f.objects g = some {latest with arrayIterator := some {live with target := none}} ∧
    f.objects id = some (hasDone r .undefined true) := by
  intro last
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  have fresh : (close mid g latest live).objects id = none :=
    (mid.get_other _ _ _ (decidedFresh free seen).symm).trans free
  refine ⟨lift (final := last) installed realm code yes ?_,published fresh (mid.get_set _ _) _ _ _,
    Heap.get_set _ _ _⟩
  refine (active_iff (h := pushed r h fn) found slot present).mpr (.inl ⟨mid,n,length,?_⟩)
  unfold rest
  rw [ite_eq_left ge]
  apply Runs.bind_normal (update seen current _)
  exact Runs.bind_normal (k := fun z => .done (Value.object z))
    (result caller opts host policy fresh r .undefined true) .done

theorem again (method : Installed h fn r .arrayNext) (found : h.objects g = some c)
    (slot : c.arrayIterator = some live) (empty : live.target = none)
    (free : h.objects id = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      (publish r h id .undefined true) (.ok (.object id)) ∧
      (publish r h id .undefined true).objects g = some c := by
  obtain ⟨m,installed,realm,code,yes⟩ := method.live
  refine ⟨lift (final := publish r (pushed r h fn) id .undefined true) installed realm code yes ?_,
    published free found _ _ _⟩
  refine (completed_iff (h := pushed r h fn) found slot empty).mpr ?_
  exact Runs.bind_normal (k := fun z => .done (Value.object z))
    (result caller opts host policy (h := pushed r h fn) free r .undefined true) .done

end Ecma262.Runtime.ContainerIterators.Array
