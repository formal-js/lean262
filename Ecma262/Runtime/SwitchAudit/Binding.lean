module

public import Ecma262.Runtime.SwitchAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open ReferenceRecords EnvironmentRecords

variable {δ : Dispatch} {r : Realm} {ctx : ExecutionContext} {stack : ContextStack}
    {h : Heap} {env : EnvId}

def kind (constant : Bool) : BindingKind :=
  if constant then .immutableBinding true else .mutableBinding false

/-- The declaration may be textually later than this selector, including
in a default clause. It is present before selection starts but has no
value yet. Both let and const shadow the outer environment. -/
theorem temporal_dead_zone (n : JSString) (strict constant leg : Bool)
    (input : Value) (body : Statement) (rest : List CaseClause)
    (fallback : Option (Statement × List CaseClause))
    (top : h.contexts = ctx :: stack) (vacant : h.envs env = none) :
    ∃ final d, Runs δ h
      (switchStatement r (.done (.value input)) [.lexical [n] constant]
        ⟨⟨((Syntax.identifierExpr strict n.val).eval r),body⟩ :: rest,fallback⟩ leg)
        final (.error (.fault .referenceError)) ∧
      final.contexts = h.contexts ∧ final.envs env = some (.declarative d) ∧
      d.outer = ctx.lexical ∧ d.bindings n = some ⟨kind constant,none⟩ := by
  let blank := Declarative.create ctx.lexical
  let allocated := store h env (.declarative blank)
  let waiting := blank.put n (some ⟨kind constant,none⟩)
  let created := store allocated env (.declarative waiting)
  let inside := {ctx with lexical := some env}
  let active := {created with contexts := inside :: stack}
  let last := {created with contexts := ctx :: stack}
  have wait : waiting.bindings n = some ⟨kind constant,none⟩ := by
    simp [waiting,Declarative.put]
  have create : Runs δ allocated (createBinding env n (kind constant)) created (.ok ()) :=
    (Container.create_iff (c := .plain) (d := blank) at_store True.intro rfl).mpr ⟨rfl,rfl⟩
  have inst : Runs δ allocated (blockDeclarationInstantiation env [.lexical [n] constant]
      (r.browser || leg)) created (.ok ()) := by
    simp only [blockDeclarationInstantiation,List.forIn_cons,Bind.bind,Program.bind_assoc,context_iff]
    refine ⟨ctx,by change h.contexts.head? = some ctx; rw [top]; rfl,?_⟩
    cases constant
    · simp only [Bool.false_eq_true,ite_false,Program.bind_assoc,
        read_at (show allocated.envs env = some (.declarative blank) from at_store)]
      simp only [show blank.hasBinding n = false from rfl,Bool.and_false,Bool.false_eq_true,ite_false,Program.bind_assoc]
      exact Runs.bind_normal create .done
    simp only [ite_true,Program.bind_assoc]
    exact Runs.bind_normal create .done
  have lookup : Runs δ active (resolveBinding n strict) active
      (.ok ⟨.binding env n,strict⟩) := by
    apply resolve_iff.mpr
    refine ⟨inside,env,rfl,rfl,.found (e := .declarative waiting) at_store ?_⟩
    apply EnvironmentRecords.finish_iff.mpr
    exact ⟨rfl,by simp [Declarative.hasBinding,wait]⟩
  have read : EnvironmentRecords.Read δ active (env,n,strict) active
      (.error (.fault .referenceError)) :=
    .uninitialized (show active.envs env = some (.declarative waiting) from at_store) rfl wait
  have error : evaluateValue δ r ((Syntax.identifierExpr strict n.val).eval r) active active
      (.error (.fault .referenceError)) := by
    refine .inl ⟨active,.ref ⟨.binding env n,strict⟩,?_,.inr ⟨_,.inr ⟨_,read,rfl⟩,rfl⟩⟩
    simp only [Syntax.identifierExpr,dite_eq_left n.property]
    exact Runs.bind_normal lookup .done
  refine ⟨last,waiting,?_,top.symm,at_store,rfl,wait⟩
  change run δ _ _ _ _
  rw [run_switch]
  refine .inl ⟨h,input,?_,ctx,by rw [top];rfl,.inl ⟨allocated,env,⟨env,vacant,rfl,rfl⟩,
    .inl ⟨created,(),inst,ctx,stack,active,top,?_,?_⟩⟩⟩
  · rw [← run_eval]
    exact Runs.done
  · rcases fallback with _|⟨_,_⟩ <;> exact .inr ⟨_,error,rfl⟩
  exact (restore_live (saved := ctx) (now := inside) (stack := stack) (final := active) rfl rfl).symm

end Ecma262.Runtime.SwitchAudit
