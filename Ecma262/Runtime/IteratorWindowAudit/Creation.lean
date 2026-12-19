module

public import Ecma262.Runtime.IteratorWindowAudit.Validation
public import Ecma262.Runtime.IteratorTransformAudit.Creation

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords
open ArrayFrom (guarded guarded_ok guarded_error)
open ArgumentAudit (expectObject run_object_required followed_assoc)
open IteratorConstructors (Installed Linked named helper)
open IteratorTransformAudit (publicCall suspend)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

inductive Op where
  | chunks | windows | take | drop
  deriving DecidableEq

def Op.tag : Op → IteratorLazyMethod
  | .chunks => .chunks
  | .windows => .windows
  | .take => .take
  | .drop => .drop

def Op.name : Op → JSString
  | .chunks => lit "chunks"
  | .windows => lit "windows"
  | .take => lit "take"
  | .drop => lit "drop"

def Op.member (op : Op) := named .iterator op.name 1 (.lazy op.tag)

theorem Op.listed (op : Op) (r : Realm) : op.member ∈ IteratorConstructors.catalog r := by
  cases op <;> simp only [IteratorConstructors.catalog,List.mem_cons,Op.member,Op.name,Op.tag,
    true_or,or_true]

inductive Plan where
  | chunks (n : Nat)
  | windows (n : Nat) (partialOk : Bool)
  | take (budget : Number)
  | drop (budget : Number)

def Plan.start (it : IteratorRecord) : Plan → LazyState
  | .chunks n => .chunks it n
  | .windows n allow => .windows it n allow []
  | .take k => .take it k
  | .drop k => .drop it k

def Plan.valid : Plan → Prop
  | .chunks n | .windows n _ => 0 < n ∧ n < 2^32
  | .take x | .drop x => ∃ q : Count, q.safe ∧ x = q.number

def temporary (obj : ObjectId) : IteratorRecord := ⟨obj,.undefined,false⟩

def check (δ : Dispatch) (r : Realm) (op : Op) (obj : ObjectId) (args : List Value) : Effect Plan :=
  let it := temporary obj
  let size := guarded δ r it (pureResult (decideSize (argument args 0)))
  let remaining := guarded δ r it (limit δ r (argument args 0))
  match op with
  | .chunks => followed size fun n => success (.chunks n)
  | .windows => followed size fun n =>
    followed (guarded δ r it (pureResult (undersized (argument args 1)))) fun allow =>
    success (.windows n allow)
  | .take => followed remaining fun x => success (.take x)
  | .drop => followed remaining fun x => success (.drop x)

/-- Getting next is outside the guard. The direct iterator record can
store a noncallable method, whose failure is delayed until first use. -/
def prepare (δ : Dispatch) (r : Realm) (op : Op) (recv : Value) (args : List Value) :
    Effect LazyState :=
  followed (expectObject recv) fun obj =>
  followed (check δ r op obj args) fun plan =>
  followed (ForOfAudit.fromObject δ obj) fun it => success (plan.start it)

variable {δ : Dispatch} {r initial : Realm} {op : Op} {recv next : Value} {args : List Value}
  {h mid z : Heap} {obj fn : ObjectId} {plan : Plan} {state : LazyState}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem run_prepare : run δ (LazyFn.prepare r op.tag recv args) = prepare δ r op recv args := by
  cases op <;> simp only [Op.tag,LazyFn.prepare,prepare,check,Plan.start,Bind.bind,pure,
    reduceCtorEq,ite_true,ite_false,run_bind,run_done,run_object_required,ObjectGrouping.run_guard,
    run_size,run_partial,run_limit,ForOfAudit.run_direct,followed_assoc,followed_success] <;> rfl

theorem run_lazy : run δ (iteratorLazy r op.tag recv args) =
    followed (prepare δ r op recv args) (fun s => suspend r (.lazy s)) := by
  simp only [iteratorLazy,Bind.bind,run_bind,run_prepare,IteratorTransformAudit.run_helper]

theorem installed (live : Installed r h) (op : Op) :
    ∃ fn, Linked r h op.member fn ∧ ∀ recv args z out,
      Runs dispatch h (publicCall r op.member recv args) z out ↔
        ArrayPublic.observe r fn (followed (prepare dispatch r op recv args)
          fun s => suspend r (.lazy s)) h z out := by
  obtain ⟨fn,link⟩ := live.methods _ (op.listed r)
  exact ⟨fn,link,fun _ _ _ _ =>
    IteratorTransformAudit.installed live link (op := op.tag) rfl run_prepare⟩

theorem pure_ok {result : Result α} {x : α} :
    pureResult result h z (.ok x) ↔ z = h ∧ result = .ok x := by
  cases result <;> simp [pureResult,success,ReferenceRecords.failure,eq_comm]

theorem checked (ok : check δ r op obj args h z (.ok plan)) : plan.valid := by
  cases op <;> simp only [check,followed_ok,guarded_ok,pure_ok,limit_ok,success,
    Except.ok.injEq] at ok
  · obtain ⟨_,_,⟨_,size⟩,_,rfl⟩ := ok
    exact ⟨(valid_size size).1,(valid_size size).2.1⟩
  · obtain ⟨_,_,⟨_,size⟩,_,_,_,_,rfl⟩ := ok
    exact ⟨(valid_size size).1,(valid_size size).2.1⟩
  all_goals
    obtain ⟨_,_,⟨_,q,_,_,valid,rfl⟩,_,rfl⟩ := ok
    exact ⟨q,valid,rfl⟩

theorem prepared : prepare δ r op (.object obj) args h z (.ok state) ↔
    ∃ mid plan next, check δ r op obj args h mid (.ok plan) ∧ plan.valid ∧
      method δ obj (.get (key "next") (.object obj)) mid z (.ok next) ∧
      state = plan.start ⟨obj,next,false⟩ := by
  simp only [prepare,expectObject,followed_success,ForOfAudit.fromObject,followed_assoc]
  simp only [followed_ok,success,Except.ok.injEq]
  constructor
  · rintro ⟨m,p,test,_,v,seen,rfl,eq⟩
    exact ⟨m,p,v,test,checked test,seen,eq⟩
  · rintro ⟨m,p,v,test,_,seen,eq⟩
    exact ⟨m,p,test,_,v,seen,rfl,eq⟩

theorem open_start (it : IteratorRecord) (plan : Plan) :
    (plan.start it).openIterators = [it] := by cases plan <;> rfl

/-- All failures after validation are failures of the next getter itself.
In particular this second disjunct has no IteratorClose or allocation. -/
theorem prepare_error {err : Abrupt} : prepare δ r op (.object obj) args h z (.error err) ↔
    check δ r op obj args h z (.error err) ∨
    ∃ mid plan, check δ r op obj args h mid (.ok plan) ∧
      method δ obj (.get (key "next") (.object obj)) mid z (.error err) := by
  simp only [prepare,expectObject,followed_success,ForOfAudit.fromObject,followed_assoc]
  simp [followed_error,success]

theorem invalid {fault : Fault} {res : Result α} {err : Abrupt} (fail : res = .error fault) :
    guarded δ r (temporary obj) (pureResult res) h z (.error err) ↔
      ∃ id reply, h.objects id = none ∧
        Runs δ (h.set id (errorCell (r.errorProto (.native fault))))
          (ZipAudit.closing r (temporary obj)) z reply ∧ err = .thrown (.object id) := by
  rw [guarded_error,fail]
  constructor
  · rintro ⟨_,_,_,_,⟨rfl,eq⟩,pub,go⟩
    cases eq
    obtain ⟨id,free,rfl,rfl⟩ := pub
    obtain ⟨⟨reply,run⟩,eq⟩ := ArrayFrom.close_throw.mp go
    exact ⟨_,_,free,run,Except.error.inj eq⟩
  · rintro ⟨id,reply,free,run,rfl⟩
    exact ⟨h,.fault fault,_,.thrown (.object id),⟨rfl,rfl⟩,⟨_,free,rfl,rfl⟩,
      ArrayFrom.close_throw.mpr ⟨⟨_,run⟩,rfl⟩⟩

theorem lazy_ok {v : Value} :
    Runs δ h (iteratorLazy r op.tag (.object obj) args) z (.ok v) ↔
    ∃ mid ready plan next id, check δ r op obj args h mid (.ok plan) ∧ plan.valid ∧
      method δ obj (.get (key "next") (.object obj)) mid ready (.ok next) ∧
      ready.objects id = none ∧
      z = ready.set id (helper r ready (.lazy (plan.start ⟨obj,next,false⟩))) ∧
      v = .object id := by
  change run δ _ _ _ _ ↔ _
  rw [run_lazy,followed_ok]
  constructor
  · rintro ⟨ready,state,valid,id,free,cell,eq⟩
    obtain ⟨mid,plan,next,test,ok,read,rfl⟩ := prepared.mp valid
    exact ⟨_,_,_,_,_,test,ok,read,free,cell,Except.ok.inj eq⟩
  · rintro ⟨mid,ready,plan,next,id,test,ok,read,free,cell,rfl⟩
    exact ⟨ready,_,prepared.mpr ⟨mid,plan,next,test,ok,read,rfl⟩,id,free,cell,rfl⟩

end Ecma262.Runtime.IteratorWindowAudit
