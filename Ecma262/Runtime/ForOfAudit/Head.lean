module

public import Ecma262.Runtime.LoopAudit
public import Ecma262.Runtime.DeclarationAudit.Effects
public import Ecma262.Runtime.DestructuringAudit.Iterator
public import Ecma262.Runtime.Interfaces

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords
open ArgumentAudit (inspect run_inspect followed_assoc followed_done)
open LoopAudit (allocateEnv instantiate install restore)

variable {δ : Dispatch} {r : Realm} {names : List JSString} {expr : Evaluation}
  {kind : IterationKind} {h mid final : Heap} {env : EnvId}

/-- The environment wraps evaluation of the reference, not GetValue.
It is restored on both normal and abrupt completion. -/
def underEnv (env : EnvId) (eval : Effect α) : Effect α := fun h final out =>
  ∃ saved, h.contexts.head? = some saved ∧
    (followed (install env) fun _ => inspect eval (restore saved)) h final out

theorem run_underEnv (env : EnvId) (p : Program α) :
    run δ (withLexicalEnvironment env p) = underEnv env (run δ p) := by
  funext h final out
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [withLexicalEnvironment,Bind.bind,EnvironmentRecords.context_iff,underEnv]
  refine exists_congr fun saved => and_congr_right fun _ => ?_
  change run δ _ _ _ _ ↔ _
  rw [run_bind,LoopAudit.run_install]
  simp only [run_inspect,LoopAudit.run_restore]

def source (δ : Dispatch) (r : Realm) (names : List JSString) (expr : Evaluation) : Effect Value :=
  if names.isEmpty then evaluateValue δ r expr
  else fun h final out => ∃ ctx, h.contexts.head? = some ctx ∧
    (followed (allocateEnv ctx.lexical) fun env =>
     followed (instantiate δ env false names) fun _ =>
     followed (underEnv env (run δ expr)) (valueOf δ r)) h final out

theorem run_source (names : List JSString) (expr : Evaluation) :
    run δ (forHeadSource r names expr) = source δ r names expr := by
  unfold forHeadSource source
  split
  · exact run_eval _
  funext h final answer
  apply propext
  change Runs δ h _ _ _ ↔ _
  simp only [Bind.bind,EnvironmentRecords.context_iff]
  refine exists_congr fun saved => and_congr_right fun _ => ?_
  change run δ _ _ _ _ ↔ _
  simp only [run_bind,LoopAudit.run_allocate,LoopAudit.run_instantiate,run_underEnv,run_value]

/-- Async iterator lookup is observable before the possible sync
fallback. A non-callable method and an absent one are distinct. -/
def asyncMethod (δ : Dispatch) (r : Realm) (v : Value) : Effect (Option ObjectId) :=
  followed (objectFor r v) fun o =>
  followed (method δ o (.get (.sym r.asyncIteratorSymbol) v)) fun
    | .undefined | .null => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

theorem run_asyncMethod (v : Value) :
    run δ (getMethod r v (.sym r.asyncIteratorSymbol)) = asyncMethod δ r v := by
  simp only [getMethod,getV,asyncMethod,Bind.bind,pure,Program.bind_assoc,run_bind,run_object,run_invoke]
  congr 1
  funext o
  congr 1
  funext fn
  cases fn <;> first | exact run_raise _ | exact run_done _ | skip
  simp only [run_bind,run_read,run_if,run_done,run_raise]

def fromObject (δ : Dispatch) (obj : ObjectId) : Effect IteratorRecord :=
  followed (method δ obj (.get (key "next") (.object obj))) fun next =>
    success {iterator := obj, nextMethod := next}

theorem run_direct (obj : ObjectId) : run δ (getIteratorDirect obj) = fromObject δ obj := by
  simp only [getIteratorDirect,Runtime.get,Bind.bind,pure,run_bind,run_invoke,run_done,fromObject]

def asynchronous (δ : Dispatch) (r : Realm) (v : Value) (ops : AsyncIteration) :
    Effect IteratorRecord :=
  followed (asyncMethod δ r v) fun
    | some fn => ArgumentAudit.iteratorFrom δ v fn
    | none => followed (ArgumentAudit.sync δ r v) fun it => run δ (ops.fromSync it)

theorem run_asynchronous (v : Value) (ops : AsyncIteration) :
    run δ (getIterator r v (some ops)) = asynchronous δ r v ops := by
  simp only [getIterator,asynchronous,Bind.bind,run_bind,run_asyncMethod]
  congr 1
  funext opt
  cases opt
  · simp only [run_bind,ArgumentAudit.run_sync]
  · exact ArgumentAudit.run_from _ _

theorem fallback (it : IteratorRecord) :
    run δ ((asyncIterationOps r).fromSync it) =
      followed (allocate {base := Ordinary.create (some r.asyncFromSyncIteratorProto), syncIterator := some it}) (fromObject δ) := by
  simp only [asyncIterationOps,asyncIteration,createAsyncFromSyncIterator,
    Bind.bind,run_bind,run_alloc,run_direct]

def acquire (δ : Dispatch) (r : Realm) (v : Value) :
    IterationKind → Effect (Option IteratorRecord)
  | .enumerate =>
    if v = .undefined ∨ v = .null then success none
    else followed (objectFor r v) fun obj =>
      followed (run δ (createForInIterator r obj)) fun id =>
      followed (fromObject δ id) fun it => success (some it)
  | .iterate => followed (ArgumentAudit.sync δ r v) fun it => success (some it)
  | .asyncIterate ops => followed (asynchronous δ r v ops) fun it => success (some it)

def head (δ : Dispatch) (r : Realm) (names : List JSString) (expr : Evaluation)
    (kind : IterationKind) : Effect (Option IteratorRecord) :=
  followed (source δ r names expr) fun v => acquire δ r v kind

theorem run_head (names : List JSString) (expr : Evaluation) (kind : IterationKind) :
    run δ (forHead r names expr kind) = head δ r names expr kind := by
  simp only [forHead,Bind.bind,run_bind,run_source,head]
  congr 1
  funext v
  cases kind with
  | enumerate =>
    simp only [acquire]
    split
    · exact run_done _
    · simp only [pure,run_bind,run_object,run_direct,run_done]
  | iterate =>
    have sync : getIterator r v none = getSyncIterator r v := rfl
    simp only [acquire,sync,pure,run_bind,ArgumentAudit.run_sync,run_done]
  | asyncIterate ops => simp only [acquire,pure,run_bind,run_asynchronous,run_done]

theorem no_iterator :
    Runs δ h (forHead r names expr kind) final (.ok none) ↔
    kind = .enumerate ∧ ∃ v, source δ r names expr h final (.ok v) ∧
      (v = .undefined ∨ v = .null) := by
  change run δ _ _ _ _ ↔ _
  rw [run_head,head,followed_ok]
  cases kind <;> simp only [acquire,followed_ok,success,Except.ok.injEq]
  all_goals first | simp; done | skip
  constructor
  · rintro ⟨mid,v,ev,done⟩
    split at done
    · next nullish => obtain ⟨rfl,_⟩ := done; exact ⟨trivial,v,ev,nullish⟩
    · simp [followed_ok,success] at done
  · rintro ⟨_,v,ev,nullish⟩
    exact ⟨final,v,ev,by rw [ite_eq_left nullish]; exact ⟨rfl,rfl⟩⟩

end Ecma262.Runtime.ForOfAudit
