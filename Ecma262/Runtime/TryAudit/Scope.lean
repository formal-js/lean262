module

public import Ecma262.Runtime.LoopAudit.Scope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TryAudit
open EnvironmentRecords ReferenceRecords
open ArgumentAudit (inspect run_inspect)
open LoopAudit (run_restore restore restoreHeap run_install install instantiate run_instantiate)

variable {δ : Dispatch} {h after final : Heap} {i : EnvId} {ctx : ExecutionContext}
    {stack : ContextStack} {names : List JSString} {d : Declarative} {answer : Outcome Completion}
    {b : CatchParameter} {body : Statement} {v : Value}

/-- The fresh declarative record is marked so that direct eval can
recognize the catch scope. No other name or resource is inherited. -/
def empty (outer : Option EnvId) : Declarative :=
  {Declarative.create outer with isCatch := true}

def pending (names : List JSString) (base : Declarative) : Declarative :=
  {base with bindings := fun x =>
    if x ∈ names then some ⟨.mutableBinding false,none⟩ else base.bindings x}

private theorem pending_cons (n : JSString) (ns : List JSString) (base : Declarative) :
    pending (n :: ns) base =
      pending ns (base.put n (some ⟨.mutableBinding false,none⟩)) := by
  unfold pending Declarative.put
  congr 1
  funext x
  by_cases eq : x = n <;> simp [eq]

/-- The loop of CreateMutableBinding calls has exactly one outcome on
distinct, fresh names. Each step updates only the new record. -/
theorem instantiate_iff (distinct : names.Nodup)
    (free : ∀ n ∈ names, d.bindings n = none) :
    instantiate δ i false names (store h i (.declarative d)) after out ↔
      after = store h i (.declarative (pending names d)) ∧ out = .ok () := by
  induction names generalizing d with
  | nil =>
    have eq : pending [] d = d := by simp [pending]
    rw [eq]
    rfl
  | cons n ns ih =>
    obtain ⟨notMem,distinct⟩ := List.nodup_cons.mp distinct
    have tail : ∀ m ∈ ns, (d.put n (some ⟨.mutableBinding false,none⟩)).bindings m = none := by
      intro m mem
      have ne : m ≠ n := by intro eq; exact notMem (eq ▸ mem)
      simp [Declarative.put,ne,free m (.tail _ mem)]
    have step {after : Heap} {out : Outcome Unit} :
        run δ (createBinding i n (.mutableBinding false)) (store h i (.declarative d)) after out ↔
          after = store h i (.declarative (d.put n (some ⟨.mutableBinding false,none⟩))) ∧
          out = .ok () := by
      erw [run,Container.create_iff (c := .plain) (d := d) at_store True.intro
        (free n (by simp)),EnvironmentRecords.replace]
      rfl
    rw [instantiate,pending_cons]
    constructor
    · rintro (⟨_,_,first,rest⟩|⟨_,bad,_⟩)
      · obtain ⟨rfl,_⟩ := step.mp first
        exact (ih distinct tail).mp rest
      · cases (step.mp bad).2
    · intro done
      exact .inl ⟨_,(),step.mpr ⟨rfl,rfl⟩,(ih distinct tail).mpr done⟩

def enter (h : Heap) (ctx : ExecutionContext) (stack : ContextStack) (i : EnvId)
    (names : List JSString) : Heap :=
  {store h i (.declarative (pending names (empty ctx.lexical))) with
   contexts := {ctx with lexical := some i} :: stack}

theorem enter_fields (n : JSString) :
    let record := pending names (empty ctx.lexical)
    (enter h ctx stack i names).envs i = some (.declarative record) ∧
    record.outer = ctx.lexical ∧ record.isCatch = true ∧ record.resources = [] ∧
    record.bindings n = if n ∈ names then some ⟨.mutableBinding false,none⟩ else none :=
  ⟨at_store,rfl,rfl,rfl,rfl⟩

/-- Failure of BindingInitialization bypasses the block. Both arms
keep the heap at the point where the inner evaluation stopped. -/
def inside (δ : Dispatch) (b : CatchParameter) (body : Statement) (v : Value)
    (i : EnvId) : Effect Completion := fun h after out =>
  (∃ error, Runs δ h (b.bindPattern v (some i)) after (.error error) ∧ out = .error error) ∨
  (∃ mid, Runs δ h (b.bindPattern v (some i)) mid (.ok ()) ∧ Runs δ mid body after out)

private theorem run_inside :
    run δ (do b.bindPattern v (some i); body) = inside δ b body v i := by
  funext h after out
  simp only [Bind.bind,run_bind,followed,inside]
  apply propext
  rw [or_comm]
  exact ⟨fun t => t.imp_right fun ⟨a,_,f,g⟩ => ⟨a,f,g⟩,
    fun t => t.imp_right fun ⟨a,f,g⟩ => ⟨a,(),f,g⟩⟩

private theorem scope_iff {p : Statement} (top : h.contexts = ctx :: stack) :
    Runs δ h (withLexicalEnvironment i p) final answer ↔
      ∃ after, Runs δ {h with contexts := {ctx with lexical := some i} :: stack} p after answer ∧
        final = restoreHeap ctx after := by
  simp only [withLexicalEnvironment,Bind.bind,context_iff,top,List.head?_cons,
    Option.some.injEq,exists_eq_left']
  change run δ _ _ _ _ ↔ _
  rw [run_bind,run_install]
  simp only [followed,install,top,List.cons.injEq,run_inspect,run_restore,inspect,restore]
  constructor
  · rintro (⟨_,_,⟨_,_,⟨rfl,rfl⟩,rfl,_⟩,_,_,run,rfl,rfl⟩|⟨_,⟨_,_,_,_,bad⟩,_⟩)
    · exact ⟨_,run,rfl⟩
    · contradiction
  · rintro ⟨_,run,rfl⟩
    exact .inl ⟨_,(),⟨_,_,⟨rfl,rfl⟩,rfl,trivial⟩,_,_,run,rfl,rfl⟩

/-- CatchClauseEvaluation for the parameterized production, on the
early-error domain. The chosen fresh identity is existential, with
all newly created bindings specified before initialization begins. -/
theorem catch_iff (distinct : b.boundNames.Nodup) (top : h.contexts = ctx :: stack) :
    Runs δ h (catchClause (some b) body v) final answer ↔
      ∃ i after, h.envs i = none ∧
        inside δ b body v i (enter h ctx stack i b.boundNames) after answer ∧
        final = restoreHeap ctx after := by
  rw [show catchClause (some b) body v = (do
    let saved ← currentContext
    let i ← newEnv (.declarative (empty saved.lexical))
    forDeclarationInstantiation i b.boundNames false
    withLexicalEnvironment i (do b.bindPattern v (some i); body)) from by
      simp only [forDeclarationInstantiation,Bind.bind,Program.bind_assoc,pure]; rfl]
  simp only [Bind.bind,context_iff,top,List.head?_cons,Option.some.injEq,exists_eq_left']
  rw [Conventions.question_iff]
  simp only [fresh_iff,Except.ok.injEq,reduceCtorEq,and_false,exists_false,false_and,or_false]
  have inner (i : EnvId) :
      Runs δ (store h i (.declarative (empty ctx.lexical))) (do
        forDeclarationInstantiation i b.boundNames false
        withLexicalEnvironment i (do b.bindPattern v (some i); body)) final answer ↔
      ∃ after, inside δ b body v i (enter h ctx stack i b.boundNames) after answer ∧
        final = restoreHeap ctx after := by
    change run δ _ _ _ _ ↔ _
    simp only [Bind.bind,run_bind,run_instantiate,followed,
      instantiate_iff distinct (d := empty ctx.lexical) (fun _ _ => rfl),
      reduceCtorEq,and_false,exists_false,false_and,or_false]
    constructor
    · rintro ⟨_,_,⟨rfl,_⟩,proof⟩
      obtain ⟨mid,run,eq⟩ := (scope_iff (h := store h i (.declarative (pending b.boundNames (empty ctx.lexical)))) top).mp proof
      refine ⟨mid,?_,eq⟩
      rw [← run_inside]
      exact run
    · rintro ⟨mid,proof,eq⟩
      refine ⟨_,(),⟨rfl,trivial⟩,(scope_iff (h := store h i (.declarative (pending b.boundNames (empty ctx.lexical)))) top).mpr ⟨mid,?_,eq⟩⟩
      rw [← run_inside] at proof
      exact proof
  constructor
  · rintro ⟨_,i,⟨_,fresh,rfl,rfl⟩,more⟩
    obtain ⟨after,run,eq⟩ := (inner i).mp more
    exact ⟨i,after,fresh,run,eq⟩
  · rintro ⟨i,after,fresh,run,eq⟩
    exact ⟨_,i,⟨i,fresh,rfl,rfl⟩,(inner i).mpr ⟨after,run,eq⟩⟩

theorem parameterless :
    Runs δ h (catchClause none body v) final answer ↔ Runs δ h body final answer := Iff.rfl

/-- A live running context keeps its VariableEnvironment across catch.
The rest of the stack need not be the caller's original stack, e.g.
after a suspension. Other heap changes of the operation are retained. -/
theorem restored {now : ExecutionContext} {below : ContextStack}
    (distinct : b.boundNames.Nodup) (top : h.contexts = ctx :: stack)
    (fresh : h.envs i = none)
    (run : inside δ b body v i (enter h ctx stack i b.boundNames) after answer)
    (active : after.contexts = now :: below) (live : now.variableEnv = ctx.variableEnv) :
    Runs δ h (catchClause (some b) body v)
      {after with contexts := {now with lexical := ctx.lexical} :: below} answer :=
  (catch_iff distinct top).mpr ⟨i,after,fresh,run,(LoopAudit.restore_live active live).symm⟩

theorem binding_failed {now : ExecutionContext} {below : ContextStack}
    (distinct : b.boundNames.Nodup) (top : h.contexts = ctx :: stack)
    (fresh : h.envs i = none)
    (failed : Runs δ (enter h ctx stack i b.boundNames)
      (b.bindPattern v (some i)) after (.error err))
    (active : after.contexts = now :: below) (live : now.variableEnv = ctx.variableEnv) :
    Runs δ h (catchClause (some b) body v)
      {after with contexts := {now with lexical := ctx.lexical} :: below} (.error err) :=
  restored distinct top fresh (.inl ⟨_,failed,rfl⟩) active live

theorem block_exit {now : ExecutionContext} {below : ContextStack}
    (distinct : b.boundNames.Nodup) (top : h.contexts = ctx :: stack)
    (fresh : h.envs i = none)
    (bound : Runs δ (enter h ctx stack i b.boundNames)
      (b.bindPattern v (some i)) mid (.ok ())) (block : Runs δ mid body after answer)
    (active : after.contexts = now :: below) (live : now.variableEnv = ctx.variableEnv) :
    Runs δ h (catchClause (some b) body v)
      {after with contexts := {now with lexical := ctx.lexical} :: below} answer :=
  restored distinct top fresh (.inr ⟨_,bound,block⟩) active live

/-- For a binding identifier the only intermediate state available
to the block has the actual thrown value in the new mutable binding. -/
def identifier (n : JSString) : CatchParameter :=
  ⟨[n],fun v eid => do initializeBinding (← required eid) n v⟩

def initialized (h : Heap) (ctx : ExecutionContext) (stack : ContextStack)
    (i : EnvId) (n : JSString) (v : Value) : Heap :=
  store (enter h ctx stack i [n]) i (.declarative
    ((pending [n] (empty ctx.lexical)).put n (some ⟨.mutableBinding false,some v⟩)))

theorem identifier_iff {n : JSString} (top : h.contexts = ctx :: stack) :
    Runs δ h (catchClause (some (identifier n)) body v) final answer ↔
      ∃ i after, h.envs i = none ∧ Runs δ (initialized h ctx stack i n v) body after answer ∧
        final = restoreHeap ctx after := by
  rw [catch_iff (b := identifier n) (by simp [identifier]) top]
  have init {i : EnvId} {after : Heap} {out : Outcome Unit} :
      Runs δ (enter h ctx stack i [n]) ((identifier n).bindPattern v (some i)) after out ↔
        after = initialized h ctx stack i n v ∧ out = .ok () := by
    simp only [identifier,Bind.bind,required_iff,Option.some.injEq,exists_eq_left']
    exact Container.initialize_iff (c := .plain) (d := pending [n] (empty ctx.lexical))
      (k := .mutableBinding false) at_store True.intro (by simp [pending])
  apply exists_congr
  intro i
  apply exists_congr
  intro after
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · rintro (⟨_,bad,_⟩|⟨_,first,proof⟩)
    · cases (init.mp bad).2
    · obtain ⟨rfl,_⟩ := init.mp first
      exact proof
  · exact fun proof => .inr ⟨_,init.mpr ⟨rfl,rfl⟩,proof⟩

end Ecma262.Runtime.TryAudit
