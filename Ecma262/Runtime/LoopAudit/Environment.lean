module

public import Ecma262.Runtime.ReferenceRecords.Calls
public import Ecma262.Runtime.Control
public import Ecma262.Runtime.BlockExecution.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open EnvironmentRecords ReferenceRecords

variable {δ : Dispatch} {h final : Heap} {old fresh : EnvId} {names : List JSString}
    {ctx : ExecutionContext} {rest : ContextStack} {out : Outcome Unit}

def allocateEnv (outer : Option EnvId) : Effect EnvId := fun h final out =>
  ∃ id, h.envs id = none ∧ final = store h id (.declarative (.create outer)) ∧ out = .ok id

theorem run_allocate (outer : Option EnvId) :
    run δ (newEnv (.declarative (.create outer))) = allocateEnv outer := by
  funext h final out
  exact propext fresh_iff

def install (id : EnvId) : Effect Unit := fun h final out =>
  ∃ ctx rest, h.contexts = ctx :: rest ∧
    final = {h with contexts := {ctx with lexical := some id} :: rest} ∧ out = .ok ()

private def Changed (h after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .replaceTop ctx, out => after = {h with contexts := ctx :: h.contexts.tail} ∧ out = .ok ()
  | _, _, _ => True

private theorem changed {cmd : Command α} (step : Executes δ h cmd final answer) :
    Changed h final cmd answer := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem run_replaceTop (ctx : ExecutionContext) :
    run δ (Program.issue (.replaceTop ctx)) = fun h final answer =>
      final = {h with contexts := ctx :: h.contexts.tail} ∧ answer = .ok () := by
  funext h final answer
  apply propext
  constructor
  · intro proof
    cases proof with
    | step change endRun => cases endRun; exact changed change
  · rintro ⟨rfl,rfl⟩
    exact .step .replaceTop .done

theorem run_install (id : EnvId) :
    run δ (setLexicalEnvironment (some id)) = install id := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step get more =>
      obtain ⟨eq,rfl⟩ := evidence get
      subst_vars
      rename_i h
      simp only [Program.bind] at more
      cases stack : h.contexts with
      | nil =>
        rw [stack] at more
        exact False.elim (no_required more)
      | cons ctx rest =>
        rw [stack] at more
        cases more with
        | step change endRun =>
          cases endRun
          obtain ⟨rfl,rfl⟩ := changed change
          exact ⟨_,_,stack,by rw [stack]; rfl,rfl⟩
  · rintro ⟨ctx,rest,stack,rfl,rfl⟩
    exact BlockExecution.set_lexical stack

/-- Copying evaluates the strict read of each previous binding after
creating a mutable uninitialized binding in the new environment. -/
def copies (δ : Dispatch) (previous current : EnvId) : List JSString → Effect Unit
  | [] => success ()
  | n :: ns =>
    followed (run δ (createBinding current n (.mutableBinding false))) fun _ =>
    followed (fun h final answer => Read δ h (previous,n,true) final answer) fun v =>
    followed (run δ (initializeBinding current n v)) fun _ => copies δ previous current ns

def copyProgram (previous current : EnvId) (ns : List JSString) : Program Unit := do
  for n in ns do
    createBinding current n (.mutableBinding false)
    initializeBinding current n (← getBindingValue previous n true)

theorem run_copy (ns : List JSString) :
    run δ (copyProgram old fresh ns) = copies δ old fresh ns := by
  have read (n : JSString) :
      run δ (getBindingValue old n true) = fun h final answer => Read δ h (old,n,true) final answer := by
    funext h final answer
    exact propext read_value_iff
  induction ns with
  | nil => exact run_done _
  | cons n ns ih =>
    simp only [copyProgram,List.forIn_cons,Bind.bind,Program.bind_assoc,run_bind,copies,read,pure,run_done,followed_success]
    simp only [copyProgram,Bind.bind,pure,run_bind,run_done] at ih
    exact congrArg (fun p => followed (run δ (createBinding fresh n (.mutableBinding false))) fun _ =>
      followed (fun h final answer => Read δ h (old,n,true) final answer) fun v =>
      followed (run δ (initializeBinding fresh n v)) fun _ => p) ih

def perIteration (δ : Dispatch) : List JSString → Effect Unit
  | [] => success ()
  | n :: ns => fun h final answer =>
    ∃ ctx previous record outer, h.contexts.head? = some ctx ∧ ctx.lexical = some previous ∧
      h.envs previous = some record ∧ record.outer = some outer ∧
      (followed (allocateEnv (some outer)) fun current =>
        followed (copies δ previous current (n :: ns)) fun _ => install current) h final answer

theorem run_perIteration (ns : List JSString) :
    run δ (createPerIterationEnvironment ns) = perIteration δ ns := by
  cases ns with
  | nil => exact run_done _
  | cons n ns =>
    funext h final answer
    apply propext
    have source : createPerIterationEnvironment (n::ns) = (do
      let previous ← required (← currentContext).lexical
      let outer ← required (← readEnv previous).outer
      let env ← newEnv (.declarative (.create (some outer)))
      copyProgram previous env (n :: ns)
      setLexicalEnvironment (some env)) := by
      simp only [createPerIterationEnvironment,List.isEmpty_cons,Bool.false_eq_true,
        ite_false,copyProgram,Bind.bind,Program.bind_assoc]
      rfl
    rw [source]
    change Runs δ h _ _ _ ↔ _
    simp only [Bind.bind,context_iff,required_iff,read_iff,perIteration,
      ←run_allocate (δ := δ),←run_copy,←run_install (δ := δ),←run_bind]
    simp only [run]
    grind

variable {δ : Dispatch} {h final : Heap} {old fresh : EnvId} {names : List JSString}
    {ctx : ExecutionContext} {rest : ContextStack} {d : Declarative}
    {values : JSString → Value} {outer : EnvId}

def copied (ns : List JSString) (values : JSString → Value) (base : Declarative) :=
  {base with bindings := fun n =>
    if n ∈ ns then some ⟨.mutableBinding false,some (values n)⟩ else base.bindings n}

theorem copied_cons (n : JSString) (ns : List JSString) (values : JSString → Value)
    (base : Declarative) :
    copied ns values ((base.put n (some ⟨.mutableBinding false,none⟩)).put n
      (some ⟨.mutableBinding false,some (values n)⟩)) =
    copied (n::ns) values base := by
  simp only [copied,Declarative.put]
  congr 1
  funext x
  by_cases same : x = n
  · simp [same]
  · simp [same]

theorem copied_run (previous : h.envs old = some (.declarative d))
    (diff : old ≠ fresh) (distinct : names.Nodup)
    (initialized : ∀ n ∈ names, ∃ kind, d.bindings n = some ⟨kind,some (values n)⟩)
    (base : Declarative) (free : ∀ n ∈ names, base.bindings n = none) :
    copies δ old fresh names (store h fresh (.declarative base))
      (store h fresh (.declarative (copied names values base))) (.ok ()) := by
  induction names generalizing base with
  | nil =>
    have empty : copied [] values base = base := by simp [copied]
    rw [empty]
    exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨notMem,distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨kind,found⟩ := initialized n (by simp)
    let waiting := base.put n (some ⟨.mutableBinding false,none⟩)
    let ready := waiting.put n (some ⟨.mutableBinding false,some (values n)⟩)
    have prior : (store h fresh (.declarative waiting)).envs old =
        some (.declarative d) := (elsewhere diff).trans previous
    refine .inl ⟨store h fresh (.declarative waiting),(),?_,
      .inl ⟨_,values n,.direct prior rfl found,
        .inl ⟨store h fresh (.declarative ready),(),?_,?_⟩⟩⟩
    · apply (Container.create_iff (c := .plain) at_store True.intro (free n (by simp))).mpr
      exact ⟨(EnvironmentRecords.replace ..).symm,rfl⟩
    · have uninit : waiting.bindings n = some ⟨.mutableBinding false,none⟩ :=
        by simp [waiting,Declarative.put]
      apply (Container.initialize_iff (c := .plain) at_store True.intro uninit).mpr
      exact ⟨(EnvironmentRecords.replace ..).symm,rfl⟩
    · rw [← copied_cons]
      apply ih distinct (fun m mem => initialized m (.tail _ mem)) ready
      intro m mem
      have ne : m ≠ n := by intro eq; exact notMem (eq ▸ mem)
      simp [ready,waiting,Declarative.put,ne,free m (.tail _ mem)]

/-- For any nonempty list of distinct initialized names and any
fresh identity, there is an execution with precisely those bindings.
The new environment is a sibling of the old one. References captured
in preceding iterations still denote the old environment. -/
theorem fresh_sibling (stack : h.contexts = ctx :: rest) (active : ctx.lexical = some old)
    (previous : h.envs old = some (.declarative d)) (parent : d.outer = some outer)
    (unused : h.envs fresh = none) (nonempty : names ≠ []) (distinct : names.Nodup)
    (initialized : ∀ n ∈ names, ∃ kind, d.bindings n = some ⟨kind,some (values n)⟩) :
    let sibling := copied names values (.create (some outer))
    let after := {store h fresh (.declarative sibling) with
      contexts := {ctx with lexical := some fresh} :: rest}
    Runs δ h (createPerIterationEnvironment names) after (.ok ()) ∧
    fresh ≠ old ∧ after.envs old = some (.declarative d) ∧ after.envs fresh =
      some (.declarative sibling) ∧ sibling.outer = d.outer ∧ sibling.resources = [] ∧
      ∀ n, sibling.bindings n =
        if n ∈ names then some ⟨.mutableBinding false,some (values n)⟩ else none := by
  have diff : old ≠ fresh := by intro eq; subst old; rw [unused] at previous; contradiction
  intro sibling after
  refine ⟨?_,Ne.symm diff,(elsewhere diff).trans previous,at_store,parent.symm,rfl,fun _ => rfl⟩
  change run δ _ _ _ _
  rw [run_perIteration]
  cases names with
  | nil => contradiction
  | cons n ns =>
    exact ⟨ctx,old,_,outer,by rw [stack]; rfl,active,previous,parent,
      .inl ⟨_,fresh,⟨_,unused,rfl,rfl⟩,.inl ⟨_,(),
        copied_run previous diff distinct initialized _ (fun _ _ => rfl),ctx,rest,stack,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.LoopAudit
