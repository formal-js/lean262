module

public import Ecma262.Runtime.SwitchAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit.Resources
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {input : Value} {id : EnvId}
    {P : Heap → Prop} {h final : Heap} {out : Outcome Completion}
    {f : Effect α} {g : α → Effect β} {cases : CaseBlock}

/-- Preservation applies to every exit, including raised exceptions. -/
def Keeps (P : Heap → Prop) (f : Effect α) : Prop :=
  ∀ ⦃h final out⦄, P h → f h final out → P final

theorem Keeps.bind (first : Keeps P f) (more : ∀ x, Keeps P (g x)) :
    Keeps P (followed f g) := by
  rintro h final out ok (⟨_,x,ran,rest⟩|⟨_,ran,_⟩)
  · exact more x (first ok ran) rest
  exact first ok ran

theorem Keeps.pure (x : α) : Keeps P (success x) := by
  rintro h final out ok ⟨rfl,_⟩
  exact ok

theorem Keeps.done (x : α) : Keeps P (run δ (.done x)) := by
  rw [run_done]
  exact .pure _

theorem Keeps.value (v : Value) :
    Keeps P (evaluateValue δ r (.done (.value v))) := by
  rw [← run_eval]
  exact .done _

def Statements (δ : Dispatch) (P : Heap → Prop) (ss : List Statement) : Prop :=
  ∀ s ∈ ss, Keeps P (run δ s)

theorem execute_keeps {ss : List Statement} (body : Statements δ P ss) (v : Value) :
    Keeps P (execute δ ss v) := by
  induction ss generalizing v with
  | nil => exact .pure _
  | cons s ss ih =>
    rw [execute]
    apply Keeps.bind (body s (by simp))
    intro c
    cases c
    · exact ih (fun t m => body t (.tail s m)) _
    all_goals exact .pure _

def Clauses (δ : Dispatch) (r : Realm) (P : Heap → Prop) (cs : List CaseClause) : Prop :=
  ∀ c ∈ cs, Keeps P (evaluateValue δ r c.selector) ∧ Keeps P (run δ c.body)

theorem bodies_keep {cs : List CaseClause} {extra : List Statement}
    (each : Clauses δ r P cs) (more : Statements δ P extra) :
    Statements δ P (cs.map CaseClause.body ++ extra) := by
  intro s mem
  rcases List.mem_append.mp mem with inside|later
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp inside
    exact (each c m).2
  exact more s later

theorem search_keeps {cs : List CaseClause} {extra : List Statement} {miss : Effect Completion}
    (each : Clauses δ r P cs) (more : Statements δ P extra) (fallback : Keeps P miss) :
    Keeps P (search δ r input extra miss cs) := by
  induction cs with
  | nil => exact fallback
  | cons c cs ih =>
    rw [search]
    apply Keeps.bind (each c (.head _)).1
    intro selector
    split
    · apply execute_keeps
      exact bodies_keep each more
    exact ih (fun d m => each d (.tail _ m))

/-- Only the computations supplied at the leaves must preserve the
invariant. Search, fall-through, default and UpdateEmpty are derived. -/
def Leaves (δ : Dispatch) (r : Realm) (P : Heap → Prop) (cases : CaseBlock) : Prop :=
  Clauses δ r P cases.beforeDefault ∧
    ∀ d after, cases.defaultPart = some (d,after) → Keeps P (run δ d) ∧ Clauses δ r P after

theorem block_keeps (each : Leaves δ r P cases) :
    Keeps P (block δ r input cases) := by
  have empty : Statements δ P [] := by intro s mem; cases mem
  obtain ⟨before,_|⟨d,after⟩⟩ := cases
  · exact search_keeps each.1 empty (.pure _)
  obtain ⟨defaultBody,later⟩ := each.2 d after rfl
  have tail : Statements δ P (d :: after.map CaseClause.body) := by
    intro s mem
    rcases List.mem_cons.mp mem with rfl|member
    · exact defaultBody
    exact bodies_keep later empty s (List.mem_append_left _ member)
  exact search_keeps each.1 tail (search_keeps later empty (execute_keeps tail _))

/-- The assertion in the pinned SwitchStatement Evaluation, line 23329,
is about the switch environment, not about nested block environments. -/
def EmptyStack (id : EnvId) (h : Heap) : Prop :=
  ∃ d, h.envs id = some (.declarative d) ∧ d.resources = []

theorem fresh_empty {parent : Option EnvId} (fresh : LoopAudit.allocateEnv parent h final (.ok id)) :
    EmptyStack id final := by
  obtain ⟨_,_,rfl,e⟩ := fresh
  cases e
  exact ⟨_,EnvironmentRecords.at_store,rfl⟩

theorem read_empty (empty : EmptyStack id h) :
    Runs δ h (resourcesOf id) h (.ok []) := by
  obtain ⟨d,lookup,nil⟩ := empty
  simp only [resourcesOf,Bind.bind,EnvironmentRecords.read_at lookup]
  rw [← nil]
  exact .step .resolve .done

def assertedScope (id : EnvId) (body : Effect Completion) : Effect Completion :=
  fun h final out => ∃ saved rest after, h.contexts = saved :: rest ∧
    body (entered h saved rest id) after out ∧ EmptyStack id after ∧
    final = LoopAudit.restoreHeap saved after

theorem scope_assertion (empty : EmptyStack id h) (each : Leaves δ r (EmptyStack id) cases) :
    scope id (block δ r input cases) h final out ↔
    assertedScope id (block δ r input cases) h final out := by
  constructor
  · rintro ⟨saved,rest,after,top,ran,restore⟩
    exact ⟨saved,rest,after,top,ran,block_keeps each (h := entered h saved rest id) empty ran,restore⟩
  rintro ⟨saved,rest,after,top,ran,_,restore⟩
  exact ⟨saved,rest,after,top,ran,restore⟩

/-- Only successful instantiation can lead to execution of the block. -/
def Initializes (δ : Dispatch) (decls : List BlockDeclaration) (web : Bool) : Prop :=
  ∀ ⦃id h final⦄, EmptyStack id h →
    Runs δ h (blockDeclarationInstantiation id decls web) final (.ok ()) →
    EmptyStack id final

theorem no_declarations (web : Bool) : Initializes δ [] web := by
  intro id h final empty ran
  simp only [blockDeclarationInstantiation,Bind.bind,EnvironmentRecords.context_iff] at ran
  obtain ⟨_,_,endRun⟩ := ran
  change Runs δ h (.done ()) final (.ok ()) at endRun
  cases endRun
  exact empty

def assertedAfter (δ : Dispatch) (r : Realm) (decls : List BlockDeclaration)
    (cases : CaseBlock) (leg : Bool) (input : Value) : Effect Completion :=
  fun h final out => ∃ saved, h.contexts.head? = some saved ∧
    (followed (LoopAudit.allocateEnv saved.lexical) fun env =>
     followed (run δ (blockDeclarationInstantiation env decls (r.browser || leg))) fun _ =>
       assertedScope env (block δ r input cases)) h final out

/-- Reinsert the draft's assertion at exactly the point before lexical
restoration. Failures in the discriminant or instantiation do not
require any assertion. No assumptions on their return values are made. -/
theorem run_with_assertion (expr : Evaluation) {decls : List BlockDeclaration} {leg : Bool}
    (init : Initializes δ decls (r.browser || leg))
    (each : ∀ id, Leaves δ r (EmptyStack id) cases) :
    run δ (switchStatement r expr decls cases leg) =
      followed (evaluateValue δ r expr) (assertedAfter δ r decls cases leg) := by
  rw [run_switch,switching]
  congr 1
  funext v h final out
  apply propext
  unfold afterTest assertedAfter
  apply exists_congr
  intro saved
  apply and_congr_right
  intro _
  unfold followed
  refine or_congr ?_ Iff.rfl
  apply exists_congr
  intro allocated
  apply exists_congr
  intro env
  apply and_congr_right
  intro fresh
  refine or_congr ?_ Iff.rfl
  apply exists_congr
  intro created
  apply exists_congr
  rintro ⟨⟩
  apply and_congr_right
  intro ready
  exact scope_assertion (init (fresh_empty fresh) ready) (each env)

end Ecma262.Runtime.SwitchAudit.Resources
