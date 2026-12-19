module

public import Ecma262.Runtime.TryAudit.Effects
public import Ecma262.Runtime.BlockExecution.Steps
public import Ecma262.Runtime.TryAudit.Scope
public import Ecma262.Runtime.DeclarationAudit.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
open EnvironmentRecords ReferenceRecords DeclarationAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {h final : Heap} {ctx : ExecutionContext} {stack : ContextStack}
    {i j : EnvId} {r : Realm} {name : JSString} {thrown value : Value}
    {strict : Bool} {rhs : AssignmentRhs}

def parameterRecord (ctx : ExecutionContext) (name : JSString) (thrown : Value) : Declarative :=
  (TryAudit.pending [name] (TryAudit.empty ctx.lexical)).put name
    (some ⟨.mutableBinding false,some thrown⟩)

/-- Entry to the nonempty catch block, after the catch parameter has
been initialized. The new block scope has no lexical declarations. -/
def frame (h : Heap) (ctx : ExecutionContext) (stack : ContextStack)
    (i j : EnvId) (name : JSString) (thrown : Value) : Heap :=
  BlockExecution.enter (TryAudit.initialized h ctx stack i name thrown)
    {ctx with lexical := some i} stack j

private theorem parameter_here (ne : i ≠ j) :
    (frame h ctx stack i j name thrown).envs i = some (.declarative (parameterRecord ctx name thrown)) := by
  unfold frame BlockExecution.enter
  rw [show ∀ z : Heap, ∀ s, ({z with contexts := s} : Heap).envs = z.envs from fun _ _ => rfl,
    elsewhere ne]
  exact at_store

private theorem resolved (ne : i ≠ j) :
    resolve δ name strict (frame h ctx stack i j name thrown) final out ↔
    final = frame h ctx stack i j name thrown ∧ out = .ok ⟨.binding i name,strict⟩ := by
  let start := frame h ctx stack i j name thrown
  have top : start.contexts.head? = some {ctx with lexical := some j} := rfl
  have block : start.envs j = some (.declarative (.create (some i))) := at_store
  have catchEnv : start.envs i = some (.declarative (parameterRecord ctx name thrown)) := parameter_here ne
  have absent : lexicalTest name (.declarative (.create (some i))) = some false := rfl
  have found : lexicalTest name (.declarative (parameterRecord ctx name thrown)) = some true := by
    simp [lexicalTest,parameterRecord,Declarative.hasBinding,Declarative.put]
  change resolve δ name strict start final out ↔ _
  simp [resolve,top]
  rw [lookup_cut block absent]
  change Lookup δ _ name strict start (some i) final out ↔ _
  rw [lookup_cut catchEnv found]
  rfl

/-- The catch parameter wins before the initializer runs. Even an
initializer that changes the lexical environment cannot redirect the
assignment. Abrupt completion skips the write. -/
theorem initializer_iff (ne : i ≠ j) :
    let start := frame h ctx stack i j name thrown
    Runs δ start (varStep r strict (.identifier name (some rhs))) final out ↔
      followed (initial δ r name rhs)
        (put δ r (.ref ⟨.binding i name,strict⟩)) start final out := by
  intro start
  change run δ _ (frame h ctx stack i j name thrown) final out ↔ _
  rw [var_action,variableAction,followed]
  simp only [resolved ne,Except.ok.injEq,reduceCtorEq]
  simp [and_assoc,start]

def assigned (start : Heap) (ctx : ExecutionContext) (i : EnvId)
    (name : JSString) (thrown value : Value) : Heap :=
  store start i (.declarative ((parameterRecord ctx name thrown).put name
    (some ⟨.mutableBinding false,some value⟩)))

theorem assigned_here :
    ∃ d, (assigned h ctx i name thrown value).envs i = some (.declarative d) ∧
      d.isCatch = true ∧ d.outer = ctx.lexical ∧
      d.bindings name = some ⟨.mutableBinding false,some value⟩ := by
  refine ⟨_,at_store,rfl,rfl,?_⟩
  simp [Declarative.put]

theorem initialized_step (ne : i ≠ j)
    (result : initial δ r name rhs (frame h ctx stack i j name thrown)
        (frame h ctx stack i j name thrown) (.ok value)) :
    let start := frame h ctx stack i j name thrown
    Runs δ start (varStep r strict (.identifier name (some rhs)))
      (assigned start ctx i name thrown value) (.ok ()) := by
  intro start
  apply (initializer_iff ne).mpr
  refine .inl ⟨_,value,result,?_⟩
  change Runs δ start (setMutableBinding i name value strict) _ _
  have present : (parameterRecord ctx name thrown).hasBinding name := by
    simp [parameterRecord,Declarative.hasBinding,Declarative.put]
  have own : (parameterRecord ctx name thrown).bindings name =
      some ⟨.mutableBinding false,some thrown⟩ := by
    simp [parameterRecord,Declarative.put]
  rw [Container.set_iff (c := .plain) (d := parameterRecord ctx name thrown)
    (parameter_here ne) True.intro present,Declarative.setMutable,own]
  exact ⟨rfl,rfl⟩

open BlockExecution

/-- A single-statement block with no lexical declarations and an empty
dispose stack. Writes to outer records need not be rolled back. -/
theorem block_run (top : h.contexts = ctx :: stack) (fresh : h.envs j = none)
    (steps : Runs δ (enter h ctx stack j) (sequence [stmt]) final (.ok result))
    (still : final.envs j = some (.declarative (.create ctx.lexical)))
    (active : final.contexts = inside ctx j :: stack) :
    Runs δ h (blockStatement r [] [stmt] web waitFor)
      {final with contexts := ctx :: stack} (.ok result) := by
  let env := Environment.declarative (.create ctx.lexical)
  let allocated := store h j env
  have head : allocated.contexts.head? = some ctx := by
    change h.contexts.head? = some ctx
    rw [top]; rfl
  have inst : Runs δ allocated (blockDeclarationInstantiation j [] (r.browser || web))
      allocated (.ok ()) := by
    simp only [blockDeclarationInstantiation,Bind.bind,context_iff]
    exact ⟨ctx,head,.done⟩
  have new : Runs δ h (newEnv env) allocated (.ok j) := .step (.newEnv fresh) .done
  simp only [blockStatement,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bind.bind,context_iff]
  refine ⟨ctx,by rw [top]; rfl,?_⟩
  apply Runs.bind_normal new
  apply Runs.bind_normal inst
  exact BlockExecution.lexical (h := allocated) (i := j) top
    (BlockExecution.dispose still steps) active

def exitHeap (h : Heap) (ctx : ExecutionContext) (stack : ContextStack)
    (i j : EnvId) (name : JSString) (thrown value : Value) : Heap :=
  {assigned (frame h ctx stack i j name thrown) ctx i name thrown value with
    contexts := ctx :: stack}

/-- With a side-effect-free initializer, the catch parameter contains
its result, and every pre-existing environment, including the variable
environment, is unchanged when the lexical scopes have been restored. -/
theorem catch_assignment (top : h.contexts = ctx :: stack)
    (free : h.envs i = none) (fresh : h.envs j = none) (ne : i ≠ j)
    (result : initial δ r name rhs (frame h ctx stack i j name thrown)
        (frame h ctx stack i j name thrown) (.ok value)) :
    let final := exitHeap h ctx stack i j name thrown value
    Runs δ h (catchClause (some (TryAudit.identifier name))
      (blockStatement r [] [variableStatement r strict [.identifier name (some rhs)]] web waitFor)
        thrown) final (.ok (.normal none)) ∧
    final.contexts = h.contexts ∧
    (∀ k e, h.envs k = some e → final.envs k = some e) ∧
    ∃ d, final.envs i = some (.declarative d) ∧ d.isCatch = true ∧ d.outer = ctx.lexical ∧
      d.bindings name = some ⟨.mutableBinding false,some value⟩ := by
  intro final
  let entered := TryAudit.initialized h ctx stack i name thrown
  let start := frame h ctx stack i j name thrown
  let changed := assigned start ctx i name thrown value
  refine ⟨?_,top.symm,?_,assigned_here⟩
  · have available : entered.envs j = none := by
      simp [entered,TryAudit.initialized,TryAudit.enter,store,ne.symm,fresh]
    have kept : changed.envs j = some (.declarative (.create (some i))) := by
      unfold changed assigned
      rw [elsewhere ne.symm]
      exact at_store
    have seq : Runs δ start (variableStatement r strict [.identifier name (some rhs)])
        changed (.ok (.normal none)) := by
      rw [var_cons]
      exact Runs.bind_normal (initialized_step ne result) .done
    let now := {ctx with lexical := some i}
    apply (TryAudit.identifier_iff top).mpr
    refine ⟨i,{changed with contexts := now :: stack},free,
      block_run (ctx := now) (stack := stack) rfl available (sequence_cons seq .done) kept rfl,?_⟩
    exact (LoopAudit.restore_live (h := {changed with contexts := now :: stack})
      (ctx := ctx) (now := now) (stack := stack) rfl rfl).symm
  · intro k e old
    have ni : k ≠ i := fun eq => by subst k; rw [free] at old; contradiction
    have nj : k ≠ j := fun eq => by subst k; rw [fresh] at old; contradiction
    simp [final,exitHeap,assigned,frame,enter,TryAudit.initialized,TryAudit.enter,store,ni,nj,old]

/-- Resolution of `this` crosses both fresh scopes. The global record
may also contain the outer, same-named var declaration. -/
theorem this_result {g : GlobalEnv} {k : EnvId} (lex : ctx.lexical = some k)
    (live : h.envs k = some (.global g)) (free : h.envs i = none) (fresh : h.envs j = none)
    (ne : i ≠ j) :
    let start := frame h ctx stack i j name thrown
    initial δ r name (.expression (do return .value (← resolveThisBinding)))
      start start (.ok g.getThis) := by
  intro start
  have ni : k ≠ i := fun eq => by subst k; rw [free] at live; contradiction
  have nj : k ≠ j := fun eq => by subst k; rw [fresh] at live; contradiction
  have unchanged : start.envs k = some (.global g) := by
    simp [start,frame,enter,TryAudit.initialized,TryAudit.enter,store,ni,nj,live]
  have own : start.envs j = some (.declarative (.create (some i))) := at_store
  have thisBinding : Runs δ start resolveThisBinding start (.ok g.getThis) := by
    refine resolve_this_iff.mpr ⟨k,.global g,⟨{ctx with lexical := some j},j,rfl,rfl,?_⟩,.done⟩
    exact .skip own rfl rfl (.skip (parameter_here ne) rfl lex (.here unchanged rfl))
  exact .inl ⟨start,.value g.getThis,thisBinding.bind_normal .done,
    .inl ⟨start,(g.getThis,.value g.getThis),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
