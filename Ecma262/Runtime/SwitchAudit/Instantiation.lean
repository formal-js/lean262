module

public import Ecma262.Runtime.SwitchAudit.Resources

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit.Resources
open EnvironmentRecords ReferenceRecords

variable {δ : Dispatch} {id : EnvId} {P : Heap → Prop}

theorem Keeps.program {p : Program α} {f : α → Program β}
    (first : Keeps P (run δ p)) (more : ∀ x, Keeps P (run δ (f x))) :
    Keeps P (run δ (Program.bind p f)) := by
  rw [run_bind]
  exact first.bind more

theorem Keeps.loop {xs : List α} {step : α → β → Program (ForInStep β)}
    (seed : β) (each : ∀ x ∈ xs, ∀ b, Keeps P (run δ (step x b))) :
    Keeps P (run δ (forIn xs seed step)) := by
  induction xs generalizing seed with
  | nil => exact .done _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Keeps.program (each x (.head _) seed)
    rintro (_|b)
    · exact .done _
    exact ih b (fun y m => each y (.tail _ m))

theorem Keeps.read {f : Environment → Program α}
    (more : ∀ d, Keeps (EmptyStack id) (run δ (f (.declarative d)))) :
    Keeps (EmptyStack id) (run δ (Program.bind (readEnv id) f)) := by
  rintro h final out ⟨d,record,empty⟩ ran
  exact more d ⟨d,record,empty⟩ ((read_at record).mp ran)

theorem Keeps.create (name : JSString) (kind : BindingKind) :
    Keeps (EmptyStack id) (run δ (createBinding id name kind)) := by
  rintro h final out ⟨d,record,empty⟩ ran
  change Runs δ _ _ _ _ at ran
  simp only [createBinding,Bind.bind,read_at record,bindingTarget] at ran
  split at ran
  · exact False.elim (no_required ran)
  obtain ⟨rfl,_⟩ := (write_iff record).mp ran
  exact ⟨_,at_store,empty⟩

theorem Keeps.initialize (name : JSString) (v : Value) :
    Keeps (EmptyStack id) (run δ (initializeBinding id name v)) := by
  rintro h final out ⟨d,record,empty⟩ ran
  change Runs δ _ _ _ _ at ran
  simp only [initializeBinding,Bind.bind,read_at record,bindingTarget] at ran
  split at ran
  · obtain ⟨rfl,_⟩ := (write_iff record).mp ran
    exact ⟨_,at_store,empty⟩
  exact False.elim (no_required ran)

theorem Keeps.assign (name : JSString) (v : Value) (strict : Bool) :
    Keeps (EmptyStack id) (run δ (setMutableBinding id name v strict)) := by
  rintro h final out ⟨d,record,empty⟩ ran
  change Runs δ _ _ _ _ at ran
  simp only [setMutableBinding,Bind.bind,read_at record,bindingTarget] at ran
  have same : ∀ d', d.setMutable name v strict = .ok d' → d'.resources = [] := by
    intro d' eq
    unfold Declarative.setMutable at eq
    split at eq <;> repeat' first | split at eq | cases eq
    all_goals exact empty
  cases e : d.setMutable name v strict with
  | ok d' =>
    rw [e] at ran
    obtain ⟨rfl,_⟩ := (write_iff record).mp ran
    exact ⟨_,at_store,same _ e⟩
  | error fault =>
    rw [e] at ran
    obtain ⟨rfl,_⟩ := finish_iff.mp ran
    exact ⟨_,record,empty⟩

/-- A function object is created by a subprogram supplied by the
compiler. Non-function declarations have no such subprogram. -/
def Functions (δ : Dispatch) (decls : List BlockDeclaration) : Prop :=
  ∀ name fn, BlockDeclaration.function name fn ∈ decls → ∀ id privateEnv,
    Keeps (EmptyStack id) (run δ (fn id privateEnv))

theorem instantiation {decls : List BlockDeclaration}
    (functions : Functions δ decls) (web : Bool) : Initializes δ decls web := by
  intro id h final empty ran
  simp only [blockDeclarationInstantiation,Bind.bind,context_iff] at ran
  obtain ⟨ctx,_,rest⟩ := ran
  refine Keeps.program (Keeps.loop _ ?_) ?_ empty rest
  · rintro (_|_) member _
    · refine Keeps.program (Keeps.loop _ ?_) ?_
      · intro name _ state
        dsimp only
        split
        · exact Keeps.program (.create _ _) (fun _ => .done _)
        refine Keeps.read ?_
        intro d
        dsimp only
        split
        · exact .done _
        exact Keeps.program (.create _ _) (fun _ => .done _)
      exact fun _ => .done _
    refine Keeps.program (Keeps.loop _ ?_) ?_
    · intro name _ state
      refine Keeps.read ?_
      intro d
      dsimp only
      split
      · exact .done _
      exact Keeps.program (.create _ _) (fun _ => .done _)
    intro _
    refine Keeps.program (functions _ _ member id ctx.privateEnv) ?_
    intro obj
    refine Keeps.read ?_
    intro d
    dsimp only
    split
    · exact Keeps.program (.assign _ _ _) (fun _ => .done _)
    exact Keeps.program (.initialize _ _) (fun _ => .done _)
  exact fun _ => .done _

theorem lexical (xs : List (List JSString × Bool)) (web : Bool) :
    Initializes δ (xs.map fun (ns,c) => .lexical ns c) web := by
  apply instantiation
  intro name fn conflict
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp conflict
  contradiction

/-- No contract is needed for the discriminant, binding allocation or
initialization. The remaining hypotheses are local to the programs
supplied as inputs to the switch compiler. -/
theorem assertion {r : Realm} {decls : List BlockDeclaration} {cases : CaseBlock}
    (expr : Evaluation) (leg : Bool) (fn : Functions δ decls)
    (each : ∀ id, Leaves δ r (EmptyStack id) cases) :
    run δ (switchStatement r expr decls cases leg) =
      followed (evaluateValue δ r expr) (assertedAfter δ r decls cases leg) :=
  run_with_assertion expr (instantiation fn _) each

end Ecma262.Runtime.SwitchAudit.Resources
