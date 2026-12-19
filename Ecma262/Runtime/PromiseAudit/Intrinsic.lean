module

public import Ecma262.Runtime.PromiseAudit.Species
public import Ecma262.Runtime.PromiseAudit.Verify

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open StandardObjects ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

variable {r caller : Realm} {h f : Heap} {obj fn : ObjectId} {id : RecordId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem Entry.code (entry : Entry r h fn op name len ctor) : Code r h fn op := by
  obtain ⟨c,found,owner,flavor,callable,_⟩ := entry.live
  exact ⟨c,found,flavor,owner,callable⟩

theorem Record.constructorAt (live : Record r h) : Constructor r h r.promiseConstructor := by
  obtain ⟨c,found,owner,flavor,callable,make,_⟩ := live.ctor.live
  exact ⟨c,found,flavor,owner,callable,make⟩

def closure (r : Realm) (op : PromiseClosure) (n : Nat) :=
  builtFunction r (.promiseClosure op) r.functionProto n JSString.empty JSString.empty

def close (h : Heap) (r : Realm) (obj : ObjectId) (op : PromiseClosure) (n : Nat) :=
  initialized h r obj (.promiseClosure op) r.functionProto n JSString.empty JSString.empty

theorem closed (h : Heap) (r : Realm) (obj : ObjectId) (op : PromiseClosure) (n : Nat) :
    (close h r obj op n).objects obj = some (closure r op n) := Heap.get_set _ _ _

theorem unchanged (h : Heap) (r : Realm) (obj : ObjectId) (op : PromiseClosure) (n : Nat)
    {o : ObjectId} (ne : o ≠ obj) :
    (close h r obj op n).objects o = h.objects o := by
  simp only [close,initialized,Heap.get_other _ _ _ _ ne]

theorem closure_entry {op : PromiseClosure} {n : Nat} (found : h.objects obj = some (closure r op n)) :
    Entry r h obj (.promiseClosure op) JSString.empty n false :=
  ⟨_,found,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The function objects used by capabilities and resolving pairs are
created on the active runtime dispatch, with non-writable name and length. -/
theorem create_closure (r : Realm) (op : PromiseClosure) (n : Nat) (free : h.objects obj = none) :
    Runs (ecmaDispatch caller opts host policy) h (createPromiseClosure r op n)
      (close h r obj op n) (.ok obj) := by
  let c := builtinCell r (.promiseClosure op) (some r.functionProto)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt n)))}
  let named := {lengthCell with initialName := some JSString.empty}
  let h₁ := h.set obj c
  let h₂ := h₁.set obj lengthCell
  let h₃ := h₂.set obj named
  have start : h₁.objects obj = some c := h.get_set _ _
  have afterLength : h₂.objects obj = some lengthCell := h₁.get_set _ _
  have afterName : h₃.objects obj = some named := h₂.get_set _ _
  refine .step (.alloc free) ?_
  refine .step (.invoke start (body := saveChange obj c (true,lengthCell.base))
    rfl (.step (.write start) .done)) ?_
  refine .step (.read afterLength) (.step (.write afterLength) ?_)
  exact .step (.invoke afterName (body := saveChange obj named (true,(closure r op n).base))
    rfl (.step (.write afterName) .done)) .done

theorem call_executor (live : Code r h fn (.promiseClosure (.executor id)))
    (empty : h.promiseRecords id = some (.executor .undefined .undefined)) (a b : Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) .undefined [a,b]) (store h id (.executor a b)) (.ok .undefined) := by
  apply (live.call_iff _ _).mpr
  rw [(closures _ _ _ false _ _ _).2]
  have inside : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (promiseCapabilityExecutor id a b)
      (store (entered r fn h) id (.executor a b)) (.ok .undefined) :=
    (executor (h := entered r fn h) empty _ _).mpr (by simp)
  exact withContext_restores _ h (store (entered r fn h) id (.executor a b)) _ _ _
    (inside.expose_normal r)

structure Ready (r : Realm) (h : Heap) : Prop where
  code : Constructor r h r.promiseConstructor
  prototype : own h r.promiseConstructor (key "prototype") = some (constant.data (.object r.promiseProto))

theorem Record.ready (live : Record r h) : Ready r h := ⟨live.constructorAt,live.forward⟩

theorem Installed.ready {i : Nat} (live : Installed r h i) : Ready r h :=
  ⟨live.properties.constructorAt,live.properties.link⟩

theorem Ready.select (live : Ready r h) :
    PromiseAudit.select (ecmaDispatch caller opts host policy) r r.promiseConstructor
      (entered r r.promiseConstructor h) (entered r r.promiseConstructor h) (.ok r.promiseProto) := by
  obtain ⟨c,found,flavor,_⟩ := live.code.live
  have link := live.prototype
  simp only [own,found,Option.bind_some] at link
  apply override
  exact CollectionInstances.builtin_get found flavor link

/-- Four fresh objects and two disjoint fresh records suffice. These
preconditions specify allocation witnesses, never a semantic budget. -/
structure Space (h : Heap) (executor o a b : ObjectId) (pair once : RecordId) : Prop where
  free : h.objects executor = none ∧ h.objects o = none ∧ h.objects a = none ∧ h.objects b = none
  separate : executor ≠ o ∧ executor ≠ a ∧ executor ≠ b ∧ o ≠ a ∧ o ≠ b ∧ a ≠ b
  records : h.promiseRecords pair = none ∧ h.promiseRecords once = none ∧ pair ≠ once

structure Generated (r : Realm) (h : Heap) (executor o a b : ObjectId) (pair once : RecordId) : Prop where
  pending : h.objects o = some (initial r.promiseProto)
  executorCode : Entry r h executor (.promiseClosure (.executor pair)) JSString.empty 2 false
  resolveCode : Entry r h a (.promiseClosure (.resolve once false)) JSString.empty 1 false
  rejectCode : Entry r h b (.promiseClosure (.resolve once true)) JSString.empty 1 false
  resolvingFuncs : h.promiseRecords pair = some (.executor (.object a) (.object b))
  promiseOrEmpty : h.promiseRecords once = some (.once (some o))

/-- A complete NewPromiseCapability execution with the intrinsic. No
premise supplies a call, property read, construction, or closure body. -/
theorem Ready.capability {executor o a b : ObjectId} {pid once : RecordId}
    (live : Ready r h) (space : Space h executor o a b pid once) :
    ∃ final, Runs (ecmaDispatch caller opts host policy) h
        (newPromiseCapability r (.object r.promiseConstructor)) final (.ok ⟨o,a,b⟩) ∧
      Generated r final executor o a b pid once ∧ final.contexts = h.contexts := by
  let δ := ecmaDispatch caller opts host policy
  obtain ⟨⟨fe,fo,fa,fb⟩,⟨eo,ea,eb,oa,ob,ab⟩,fp,fs,ps⟩ := space
  obtain ⟨c,found,flavor,owner,callable,make⟩ := live.code.live
  have ce : r.promiseConstructor ≠ executor := by
    intro same
    rw [←same,found] at fe
    contradiction
  let s := store h pid (.executor .undefined .undefined)
  let start := close s r executor (.executor pid) 2
  let inside := entered r r.promiseConstructor start
  have ctor : start.objects r.promiseConstructor = some c :=
    (unchanged _ _ _ _ _ ce).trans found
  have same : Ready r start := by
    have link := live.prototype
    simp only [own,found,Option.bind_some] at link
    refine ⟨⟨c,ctor,flavor,owner,callable,make⟩,?_⟩
    simp only [own,ctor,Option.bind_some]
    exact link
  let alloc := inside.set o (initial r.promiseProto)
  let saved := store alloc once (.once (some o))
  let left := close saved r a (.resolve once false) 1
  let both := close left r b (.resolve once true) 1
  have unchanged₀ (q : ObjectId) (ne : q ≠ executor) : inside.objects q = h.objects q :=
    unchanged s r executor (.executor pid) 2 ne
  have unchanged₁ (q : ObjectId) (ne : q ≠ o) : saved.objects q = inside.objects q :=
    Heap.get_other _ _ _ _ ne
  have unchanged₂ (q : ObjectId) (ne : q ≠ a) (ne' : q ≠ b) : both.objects q = saved.objects q :=
    (unchanged _ _ _ _ _ ne').trans (unchanged _ _ _ _ _ ne)
  have freeO : inside.objects o = none := (unchanged₀ o eo.symm).trans fo
  have freeR : alloc.promiseRecords once = none := by
    change s.promiseRecords once = none
    simp only [s,store,ite_eq_right ps.symm,fs]
  have freeA : saved.objects a = none :=
    (unchanged₁ a oa.symm).trans ((unchanged₀ a ea.symm).trans fa)
  have freeB : left.objects b = none := (unchanged _ _ _ _ _ ab.symm).trans
    ((unchanged₁ b ob.symm).trans ((unchanged₀ b eb.symm).trans fb))
  have exec : both.objects executor = some (closure r (.executor pid) 2) :=
    (unchanged₂ _ ea eb).trans ((unchanged₁ _ eo).trans (closed _ _ _ _ _))
  have link : both.promiseRecords pid = some (.executor .undefined .undefined) := by
    change saved.promiseRecords pid = _
    simp only [saved,store,ite_eq_right ps]
    exact stored h pid _
  have made : pair δ r o alloc both (.ok (a,b)) :=
    .inl ⟨_,once,⟨_,freeR,rfl,rfl⟩,.inl ⟨_,_,create_closure _ _ _ freeA,
      .inl ⟨_,_,create_closure _ _ _ freeB,rfl,rfl⟩⟩⟩
  let done := store both pid (.executor (.object a) (.object b))
  let final := {done with contexts := start.contexts}
  have supplied : Runs δ both (call (.object executor) .undefined [.object a,.object b])
      done (.ok .undefined) := call_executor (closure_entry exec).code link _ _
  have inner : Runs δ inside (promiseConstructor r (some r.promiseConstructor) (.object executor))
      done (.ok o) := by
    change run _ _ _ _ _
    rw [run_create,create]
    refine .inl ⟨inside,true,positive.mpr ⟨rfl,executor,rfl,_,closed s r executor (.executor pid) 2,rfl⟩,?_⟩
    refine .inl ⟨_,_,same.select,.inl ⟨_,o,⟨_,freeO,rfl,rfl⟩,?_⟩⟩
    refine .inl ⟨both,_,made,done,.ok .undefined,?_,rfl,rfl⟩
    change run _ _ _ _ _ at supplied
    rw [run_call] at supplied
    exact supplied
  have manufactured : Runs δ start (construct r.promiseConstructor [.object executor])
      final (.ok o) := same.code.construct (args := [.object executor]) inner
  have ra : final.objects a = some (closure r (.resolve once false) 1) :=
    (unchanged _ _ _ _ _ ab).trans (closed _ _ _ _ _)
  have rb : final.objects b = some (closure r (.resolve once true) 1) := closed _ _ _ _ _
  have last : final.promiseRecords pid = some (.executor (.object a) (.object b)) :=
    stored both pid _
  refine ⟨final,capability_iff.mpr ?_,⟨?_,closure_entry exec,closure_entry ra,
    closure_entry rb,last,?_⟩,rfl⟩
  · exact ⟨_,pid,start,executor,rfl,⟨_,found,make⟩,fp,
      create_closure _ _ _ fe,manufactured,last,⟨_,ra,rfl⟩,⟨_,rb,rfl⟩⟩
  · exact (unchanged₂ o oa ob).trans (Heap.get_set _ _ _)
  · change done.promiseRecords once = _
    simp only [done,store,ite_eq_right ps.symm]
    exact stored alloc once _

end Ecma262.Runtime.PromiseAudit
