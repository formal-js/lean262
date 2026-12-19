module

public import Ecma262.Runtime.ObjectDescriptors.Write

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

abbrev Records := List (Key × Descriptor)

/-- ObjectDefineProperties, steps 3–4. A snapshot of the keys is used, but
the own descriptor for each key is consulted at the point it is visited. -/
def collect (δ : Dispatch) (r : Realm) (props : ObjectId) : List Key → Records → Effect Records
  | [], ds => success ds
  | k :: ks, ds => followed (method δ props (.own k)) fun p =>
    if p.any Property.enumerable then
      followed (method δ props (.get k (.object props))) fun a =>
      followed (attributes δ r a) fun d =>
      collect δ r props ks (ds ++ [(k,d)])
    else collect δ r props ks ds

/-- Steps 5–6. Definitions proceed in the same order. An abrupt completion
at a later key leaves all changes through the failing operation in place. -/
def commit (δ : Dispatch) (o : ObjectId) : Records → Effect Value
  | [] => success (.object o)
  | (k,d) :: rest => followed (GlobalAudit.define δ o k d) fun _ => commit δ o rest

def batch (δ : Dispatch) (r : Realm) (o : ObjectId) (properties : Value) : Effect Value :=
  followed (objectFor r properties) fun props =>
  followed (method δ props .ownKeys) fun ks =>
  followed (collect δ r props ks []) (commit δ o)

private def writes (o : ObjectId) (ds : Records) : Program Value := do
  for (k,d) in ds do definePropertyOrThrow o k d
  return .object o

private theorem run_writes (ds : Records) : run δ (writes o ds) = commit δ o ds := by
  induction ds with
  | nil => exact run_done _
  | cons pair ds ih =>
    rcases pair with ⟨k,d⟩
    unfold writes at *
    simp only [List.forIn_cons,commit,Bind.bind,pure,Program.bind_assoc,run_bind,
      GlobalAudit.run_define,run_done,followed_success]
    apply congrArg (followed _)
    funext u
    simpa only [Bind.bind,pure,run_bind,run_done] using ih

private def stage (r : Realm) (o props : ObjectId) (ks : List Key) (rev : Records) :
    Program Value := do
  let mut ds := rev
  for k in ks do
    if (← invoke props (.own k)).any Property.enumerable then
      let d ← toPropertyDescriptor r (← Runtime.get props k)
      ds := (k,d) :: ds
  writes o ds.reverse

/-- The implementation prepends, then reverses once. This invariant
identifies its intermediate states with the draft's forward appends. -/
private theorem run_stage (ks : List Key) (rev : Records) :
    run δ (stage r o p ks rev) = followed (collect δ r p ks rev.reverse) (commit δ o) := by
  induction ks generalizing rev with
  | nil =>
    rw [collect,followed_success]
    exact run_writes _
  | cons k ks ih =>
    unfold stage at *
    simp only [List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,run_invoke,
      collect,followed_assoc]
    apply congrArg (followed _)
    funext prop
    split
    · simp only [Runtime.get,run_bind,run_invoke,run_attributes,
        run_done,followed_success,followed_assoc]
      apply congrArg (followed _)
      funext v
      apply congrArg (followed _)
      funext d
      simpa only [List.reverse_cons,Bind.bind,pure,Runtime.get,run_bind] using ih ((k,d)::rev)
    · simpa only [Bind.bind,pure,run_bind,run_done,followed_success] using ih rev

theorem run_batch (properties : Value) :
    run δ (objectDefineProperties r o properties) = batch δ r o properties := by
  change run δ (Program.bind (toObject r properties) fun props =>
    Program.bind (invoke props .ownKeys) fun ks => stage r o props ks []) = _
  simp only [batch,run_bind,run_object,run_invoke,run_stage,List.reverse_nil]


def single (δ : Dispatch) (r : Realm) (target name attrs : Value) : Effect Value :=
  followed (ArgumentAudit.expectObject target) fun o =>
  followed (convert δ r name) fun k =>
  followed (attributes δ r attrs) fun d =>
  followed (GlobalAudit.define δ o k d) fun _ => success target

def many (δ : Dispatch) (r : Realm) (target properties : Value) : Effect Value :=
  followed (ArgumentAudit.expectObject target) fun o => batch δ r o properties

def create (δ : Dispatch) (r : Realm) (proto properties : Value) : Effect Value :=
  followed (ReflectAudit.asPrototype proto) fun t =>
  followed (fresh t) fun o =>
    if properties = .undefined then success (.object o) else batch δ r o properties

theorem run_defineProperty (target name attrs : Value) :
    run δ (ObjectFn.defineProperty r target name attrs) = single δ r target name attrs := by
  simp only [ObjectFn.defineProperty,single,Bind.bind,pure,run_bind,run_done,
    ArgumentAudit.run_object_required,ReflectAudit.key_step,run_attributes,GlobalAudit.run_define]

theorem run_defineProperties (target properties : Value) :
    run δ (ObjectFn.defineProperties r target properties) = many δ r target properties := by
  simp only [ObjectFn.defineProperties,many,Bind.bind,run_bind,
    ArgumentAudit.run_object_required,run_batch]

theorem run_create (proto properties : Value) :
    run δ (ObjectFn.create r proto properties) = create δ r proto properties := by
  simp only [ObjectFn.create,create,Bind.bind,pure,run_bind,run_if,run_fresh,
    ReflectAudit.prototype,run_done,run_batch]

theorem create_without_descriptors (proto : Option ObjectId) :
    run δ (ObjectFn.create r (protoValue proto) .undefined) =
    followed (fresh proto) (fun o => success (.object o)) := by
  cases proto <;> simp [run_create,create,ReflectAudit.asPrototype,protoValue,followed_success]

theorem define_object (target : ObjectId) (k : Key) (attrs : Value) :
    run δ (ObjectFn.defineProperty r (.object target) (keyValue k) attrs) =
      followed (attributes δ r attrs) (fun d =>
      followed (GlobalAudit.define δ target k d) fun _ => success (.object target)) := by
  simp only [run_defineProperty,single,ArgumentAudit.expectObject,normalized,followed_success]

theorem define_objects (target props : ObjectId) :
    run δ (ObjectFn.defineProperties r (.object target) (.object props)) =
      followed (method δ props .ownKeys) (fun ks =>
      followed (collect δ r props ks []) (commit δ target)) := by
  simp only [run_defineProperties,many,ArgumentAudit.expectObject,batch,objectFor,followed_success]

/-- Every failed commit has a first failing record, with successful
definitions of exactly the preceding records and no rollback. -/
theorem commit_error {ds : Records} {err : Abrupt} :
    commit δ o ds h final (.error err) ↔
    ∃ before k d after mid, ds = before ++ (k,d) :: after ∧
      commit δ o before h mid (.ok (.object o)) ∧
      GlobalAudit.define δ o k d mid final (.error err) := by
  induction ds generalizing h with
  | nil => simp [commit,success]
  | cons pair ds ih =>
    obtain ⟨k,d⟩ := pair
    rw [commit,followed_error]
    constructor
    · rintro (bad|⟨m,_,step,rest⟩)
      · exact ⟨[],k,d,ds,h,rfl,⟨rfl,rfl⟩,bad⟩
      obtain ⟨xs,l,e,ys,n,rfl,prev,bad⟩ := ih.mp rest
      exact ⟨(k,d)::xs,l,e,ys,n,rfl,.inl ⟨m,(),step,prev⟩,bad⟩
    · rintro ⟨xs,l,e,ys,n,eq,prev,bad⟩
      cases xs with
      | nil =>
        simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at eq
        rcases eq with ⟨⟨rfl,rfl⟩,rfl⟩
        have : n = h := prev.1
        exact .inl (this ▸ bad)
      | cons x xs =>
        simp only [List.cons_append,List.cons.injEq] at eq
        rcases eq with ⟨rfl,rfl⟩
        rw [commit,followed_ok] at prev
        obtain ⟨m,u,step,rest⟩ := prev
        exact .inr ⟨m,u,step,ih.mpr ⟨xs,l,e,ys,n,rfl,rest,bad⟩⟩

end Ecma262.Runtime.ObjectDescriptors
