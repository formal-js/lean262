module

public import Ecma262.Runtime.AsyncFunctionAuditAwait

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open PromiseAudit PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r caller : Realm} {h f : Heap} {o : ObjectId} {cap : PromiseCapability}
    {opts : ScriptSyntax.Options} {ctx : ExecutionContext} {id : RecordId}
    {v : Value} {i k j n : Nat} {reject : Bool}

/-- An await expression whose operand evaluates to the object. -/
def awaited (o : ObjectId) : Syntax.Expr :=
  {code := .await (.literal (.object o))}

def returnAwait (r : Realm) (o : ObjectId) : Statement :=
  (ArrowAudit.returning (awaited o)).run r

theorem translated (r : Realm) (o : ObjectId) :
    (Syntax.result (.await (.literal (.object o))) : Syntax.Part) =
      .expression (awaited o) ∧
    (awaited o).eval r = (do return .value (← await r (.object o))) ∧
    returnAwait r o = Program.bind (await r (.object o)) (fun v => .done (.returnValue v)) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [returnAwait,awaited,ArrowAudit.returning,ScriptBody.run,IR.Stmt.denote,
    IR.Code.denote,returnStatement,evalValue,Bind.bind,Program.bind_assoc]
  rfl

def response (r : Realm) (answer : Outcome Value) : Statement :=
  completed r (Program.bind (.endWith answer) fun v => .done (.returnValue v))

private theorem split (r : Realm) (p : Program α) (k : α → Statement) :
    completed r (Program.bind p k) =
      Program.bind p.capture (fun a => completed r (Program.bind (.endWith a) k)) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [completed,Program.bind,Program.capture,Bind.bind] at *; simp only [*]

theorem awaiting (r : Realm) (o : ObjectId) :
    completed r (returnAwait r o) =
      Program.bind (await r (.object o)).capture (response r) := by
  rw [(translated r o).2.2,split]
  rfl

theorem responded (r : Realm) (reject : Bool) (v : Value) :
    ∃ result, Exit result reject v ∧ response r (answer reject v) = .done result := by
  cases reject
  · exact ⟨_,.returned v,rfl⟩
  · exact ⟨_,.thrown v,rfl⟩

/-- The saved continuation for the async concise body with expression
`await p`. Restoration occurs in a later job, never inline during Await. -/
structure Waiting (r : Realm) (h : Heap) (cap : PromiseCapability) (id : RecordId)
    (k n : Nat) (reject : Bool) (ctx : ExecutionContext) : Prop where
  paused : h.suspensions n = some ⟨ctx,cap,response r⟩
  ordinary : h.generatorAwaits n = none
  code : Code r h (handler k reject) (.promiseClosure (.resume n reject))
  pending : h.objects cap.promise = some (initial r.promiseProto)
  pair : Pair r h id cap.resolve cap.reject
  valid : Available h id cap.promise

theorem suspend (live : Installed r h i) (cell : h.objects o = some (plain r (outcome reject v)))
    (clear : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (top : h.contexts.head? = some ctx)
    (fresh : h.suspensions h.nextSuspension = none) (other : h.generatorAwaits h.nextSuspension = none) :
    ∃ f, Runs (ecmaDispatch caller opts) h (evaluate r (.done ()) (returnAwait r o)) f
          (.ok (.object ⟨k+1⟩)) ∧
      Waiting r f (capAt k) ⟨j+1⟩ (k+4) h.nextSuspension reject ctx ∧
      f.promiseJobs = h.promiseJobs ++
        [⟨.reaction (continuation (k+4) reject) v,some r,getActiveScriptOrModule (ctx :: h.contexts)⟩] ∧
      f.contexts = h.contexts ∧ f.nextSuspension = h.nextSuspension + 1 ∧
      f.rejectionEvents = if reject then h.rejectionEvents ++ [(o,true)] else h.rejectionEvents := by
  let δ := ecmaDispatch caller opts
  let made := finish r h k j
  let pre := {made with contexts := ctx :: made.contexts}
  obtain ⟨create,ex,pending,pair,valid,tail,_,jobs⟩ :=
    factory (caller := caller) (opts := opts) live clear free
  have same : Extends made pre := ⟨fun _ _ x => x,fun _ _ x => x⟩
  have installed := (ex.trans same).installed live
  have found := (ex.trans same).1 _ _ cell
  obtain ⟨mid,ready,info⟩ :=
    register (caller := caller) (opts := opts) (k := k+4) installed found tail
  let final := save made mid h.nextSuspension ⟨ctx,capAt k,response r⟩
  have fresh' : mid.suspensions pre.nextSuspension = none := by rw [info.suspended]; exact fresh
  have ne : (⟨k+1⟩ : ObjectId) ≠ o := by
    intro eq
    rw [← eq] at cell
    rw [clear _ (by simp)] at cell
    contradiction
  have paused : AsyncRun δ made ctx (capAt k) (completed r (returnAwait r o)) final := by
    rw [awaiting]
    exact wait ready info.contexts fresh' _ _
  have keep {fn : ObjectId} {op : Builtin} (c : Code r made fn op) : Code r final fn op := by
    obtain ⟨_,found,flavor,owner,callable⟩ := c.live
    exact ⟨_,info.objects _ _ (away (same.thenCode c) (same.1 _ _ (ex.1 _ _ cell))) found,
      flavor,owner,callable⟩
  have available : Available final ⟨j+1⟩ ⟨k+1⟩ := by
    change mid.promiseRecords _ = _
    rw [info.records]
    exact valid
  refine ⟨final,Runs.bind_normal create ((start_iff ..).mpr ⟨.inl ⟨made,ctx,.done,top,paused⟩,rfl⟩),
    ⟨(saved ..).1,?_,preserve (info.code reject) rfl,info.objects _ _ ne pending,
      ⟨keep pair.resolve,keep pair.reject⟩,available⟩,?_,rfl,info.next,info.events⟩
  · change mid.generatorAwaits _ = _
    rw [info.generators]
    exact other
  · exact info.job.trans (by rw [show pre.promiseJobs = h.promiseJobs from jobs]; rfl)

end Ecma262.Runtime.AsyncFunctionAudit
