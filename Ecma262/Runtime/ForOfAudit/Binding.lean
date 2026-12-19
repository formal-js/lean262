module

public import Ecma262.Runtime.ForOfAudit.Target

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords EnvironmentRecords
open ArgumentAudit (inspect followed_assoc)
open LoopAudit (allocateEnv instantiate scope cleanup restoreHeap)
open DeclarationAudit (push)

variable {δ : Dispatch} {r : Realm} {ctx : ExecutionContext} {tail : ContextStack}
  {h mid final : Heap} {outer : Option EnvId} {id : EnvId} {constant strict : Bool}
  {names : List JSString} {n : JSString} {v : Value} {stmt : Statement} {w : Option AwaitOp}

def active (h : Heap) (ctx : ExecutionContext) (tail : ContextStack) (id : EnvId)
    (outer : Option EnvId) (constant : Bool) (names : List JSString) : Heap :=
  store {h with contexts := {ctx with lexical := some id} :: tail}
    id (.declarative (declare constant names (.create outer)))

/-- Derive the exact heap on entry to binding initialization, and restore
the saved environment after disposal, regardless of the outcome. -/
theorem fresh_step (init : EnvId → Effect Unit) (unique : names.Nodup)
    (top : h.contexts = ctx :: tail) :
    lexicalStep δ r outer names constant init stmt w h final out ↔
      ∃ id last, h.envs id = none ∧
        cleanup δ r id w (followed (init id) fun _ => run δ stmt)
          (active h ctx tail id outer constant names) last out ∧
        final = restoreHeap ctx last := by
  let allocate := followed (allocateEnv outer) fun id =>
    followed (instantiate δ id constant names) fun _ => success id
  have split : lexicalStep δ r outer names constant init stmt w =
      followed allocate fun id => scope δ r id w (followed (init id) fun _ => run δ stmt) := by
    simp only [lexicalStep,allocate,followed_assoc,followed_success]
  rw [split]
  have fresh (last : Heap) (answer : Outcome EnvId) : allocate h last answer ↔ _ :=
    fresh_environment (δ := δ) (constant := constant) (outer := outer) unique
  constructor
  · rintro (⟨_,_,opened,saved,live,rest⟩|⟨_,bad,_⟩)
    · obtain ⟨id,empty,rfl,eq⟩ := (fresh _ _).mp opened
      cases eq
      change h.contexts.head? = some saved at live
      rw [top] at live
      cases live
      rcases rest with ⟨_,_,⟨_,_,eq,rfl,_⟩,last,_,ran,rfl,rfl⟩|⟨_,⟨_,_,_,_,bad⟩,_⟩
      · change h.contexts = _ at eq
        rw [top] at eq
        cases eq
        exact ⟨_,_,empty,ran,rfl⟩
      · contradiction
    · obtain ⟨_,_,_,bad⟩ := (fresh _ _).mp bad
      contradiction
  · rintro ⟨id,last,empty,ran,rfl⟩
    exact .inl ⟨_,id,(fresh _ _).mpr ⟨id,empty,rfl,rfl⟩,ctx,
      by change h.contexts.head? = _; rw [top]; rfl,
      .inl ⟨_,_,⟨ctx,tail,top,rfl,rfl⟩,last,_,ran,rfl,rfl⟩⟩

def waiting (ctx : ExecutionContext) (tail : ContextStack) (h : Heap) (id : EnvId)
    (outer : Option EnvId) (constant : Bool) (n : JSString) :=
  active h ctx tail id outer constant [n]

theorem single_local (kind : Option DisposeKind) :
    single δ r n strict kind v id (waiting ctx tail h id outer constant n) final out ↔
      DeclarationAudit.finishBinding δ r ⟨.binding id n,strict⟩ kind v
        (waiting ctx tail h id outer constant n) final out := by
  have localRef := fun last answer => resolve_local (δ := δ) (strict := strict) (name := n)
    (h := waiting ctx tail h id outer constant n)
    (ctx := {ctx with lexical := some id}) (final := last) (out := answer)
    (d := declare constant [n] (.create outer)) rfl rfl at_store
    (by simp [Declarative.hasBinding,declare])
  cases kind <;>
    simp [single,followed,localRef,DeclarationAudit.finishBinding,and_assoc]

theorem single_initializes :
    single δ r n strict none v id (waiting ctx tail h id outer constant n) final out ↔
      final = store (waiting ctx tail h id outer constant n) id
        (.declarative ((declare constant [n] (.create outer)).put n
          (some ⟨(pending constant).kind,some v⟩))) ∧ out = .ok () := by
  rw [single_local]
  exact Container.initialize_iff (d := declare constant [n] (.create outer)) (c := .plain)
    at_store trivial (by simp [declare,pending])

/-- A failed GetDisposeMethod cannot reach initialization of the loop
binding or evaluation of the loop body. -/
theorem single_abrupt (kind : DisposeKind)
    (failed : DeclarationAudit.acquire δ r kind v (waiting ctx tail h id outer true n)
      final (.error err)) :
    single δ r n strict (some kind) v id (waiting ctx tail h id outer true n)
      final (.error err) := by
  rw [single_local]
  exact .inr ⟨_,.inr ⟨_,failed,rfl⟩,rfl⟩

theorem single_acquired {d : Declarative} {kind : DisposeKind} {resource : DisposableResource}
    (obtained : DeclarationAudit.acquire δ r kind v (waiting ctx tail h id outer true n)
      mid (.ok (some resource)))
    (record : mid.envs id = some (.declarative d))
    (pendingName : d.bindings n = some ⟨.immutableBinding true,none⟩) :
    single δ r n strict (some kind) v id (waiting ctx tail h id outer true n)
      (store mid id (.declarative
        ({d with resources := d.resources ++ [resource]}.put n
          (some ⟨.immutableBinding true,some v⟩)))) (.ok ()) := by
  rw [single_local]
  simp only [DeclarationAudit.finishBinding,followed_assoc]
  exact .inl ⟨_,_,obtained,(DeclarationAudit.push_initialize
    (c := .plain) (d := d) record trivial pendingName resource).mpr ⟨rfl,rfl⟩⟩

/-- A throw during acquisition proceeds directly to the scope cleanup.
For a still empty stack, the current scope is restored and the throw
becomes the pending completion for the iterator. -/
theorem acquisition_throw {kind : DisposeKind} {reason : Value} {d : Declarative}
    (top : h.contexts = ctx :: tail) (fresh : h.envs id = none)
    (failed : DeclarationAudit.acquire δ r kind v (waiting ctx tail h id ctx.lexical true n)
      mid (.error (.thrown reason)))
    (env : mid.envs id = some (.declarative d)) (empty : d.resources = []) :
    targetStep δ r ctx.lexical (.lexical n true strict (some kind)) v stmt w
      h (restoreHeap ctx mid) (.ok (.throw reason)) := by
  rw [targetStep,fresh_step _ (by simp) top]
  refine ⟨id,mid,fresh,?_,rfl⟩
  have saved : Runs δ mid (resourcesOf id) mid (.ok []) := by
    rw [← empty]
    exact .step (.readEnv env) (.step .resolve .done)
  exact .inl ⟨_,_,⟨_,.error (.thrown reason),.inr ⟨_,single_abrupt kind failed,rfl⟩,rfl,rfl⟩,
    .inl ⟨_,_,saved,.done⟩⟩

end Ecma262.Runtime.ForOfAudit
