module

public import Ecma262.Runtime.AssignmentAudit.Names
public import Ecma262.Runtime.Modules

@[expose] public section

namespace Ecma262.Runtime.ModuleEarlyAudit
open Grammar ScriptSyntax ReferenceRecords EnvironmentRecords AssignmentAudit LogicalAudit

variable {s : JSString} {h final : Heap} {δ : Dispatch} {env : EnvId}
    {ctx : ExecutionContext} {y : Syntax.Expr} {r : Realm}

/-- The two outcomes of the binding step in InitializeEnvironment for
an import. A resolved namespace is initialized as a direct immutable
binding. A named import uses a live indirection. -/
inductive Imported (h : Heap) (env : EnvId) (s : JSString) : Prop where
  | indirect (here : h.envs env = some (.module m)) (alias : m.imports s = some link)
  | namespaceObject (here : h.envs env = some (.module m)) (free : m.imports s = none)
      (slot : m.bindings s = some ⟨.immutableBinding true,some (.object ns)⟩)

theorem Imported.present (bound : Imported h env s) :
    ∃ m, h.envs env = some (.module m) ∧ m.hasBinding s = true := by
  cases bound with
  | indirect live alias => exact ⟨_,live,by simp [ModuleEnv.hasBinding,alias]⟩
  | namespaceObject live free slot =>
    exact ⟨_,live,by simp [ModuleEnv.hasBinding,Declarative.hasBinding,slot]⟩

theorem Imported.readOnly (bound : Imported h env s) :
    Runs δ h (setMutableBinding env s v true) final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  cases bound with
  | indirect live alias => exact import_immutable live alias
  | @namespaceObject m ns live free slot =>
    have present : m.toDeclarative.hasBinding s = true := by simp [Declarative.hasBinding,slot]
    rw [Container.set_iff (c := .module m) live free present]
    simp [Declarative.setMutable,slot]

theorem Imported.resolve (bound : Imported h env s)
    (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some env) :
    Runs δ h (resolveBinding s true) final out ↔
      final = h ∧ out = .ok ⟨.binding env s,true⟩ := by
  obtain ⟨m,here,yes⟩ := bound.present
  have test : lexicalTest s (.module m) = some true := congrArg some yes
  rw [resolve_iff]
  simp [top,lex,lookup_cut here test]

/-- Only successful RHS completions reach PutValue. The heap used for
that step is the RHS post-state, and the captured reference still
designates the original environment even if the execution stack changed. -/
theorem imported_plain (bound : Imported h env s)
    (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some env)
    (preserves : ∀ after v, namedRight δ r s y h after (.ok v) → Imported after env s) :
    identifierEffects δ r true s y .plain h final out ↔
      (∃ e, namedRight δ r s y h final (.error e) ∧ out = .error e) ∨
      (∃ v, namedRight δ r s y h final (.ok v) ∧ out = .error (.fault .typeError)) := by
  have left : ∀ after result,
      run δ (do return .ref (← resolveBinding s true) : Evaluation) h after result ↔
      after = h ∧ result = .ok (.ref ⟨.binding env s,true⟩) := by
    intro after result
    simp only [Bind.bind,pure,run_bind,run_done]
    simp [followed,run,bound.resolve top lex,success]
    grind
  unfold identifierEffects
  simp only [followed,left,Except.ok.injEq,reduceCtorEq,and_false,false_and,exists_false,or_false]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,⟨after,v,rhs,finish⟩|early⟩
    · have post := preserves _ _ rhs
      simp only [put,run,post.readOnly,reduceCtorEq,and_false,false_and,exists_false,
        false_or,Except.error.injEq] at finish
      obtain ⟨_,⟨rfl,rfl⟩,rfl⟩ := finish
      exact .inr ⟨_,rhs,rfl⟩
    · exact .inl early
  · rintro (early|⟨v,rhs,rfl⟩)
    · exact ⟨_,_,⟨rfl,rfl⟩,.inr early⟩
    · exact ⟨_,_,⟨rfl,rfl⟩,.inl ⟨_,_,rhs,.inr ⟨_,(preserves _ _ rhs).readOnly.mpr ⟨rfl,rfl⟩,rfl⟩⟩⟩

/-- The compiler accepts a strict simple assignment to an imported
identifier. No GetBindingValue precondition is needed on the source
module and a failure of the RHS is preserved exactly. -/
theorem compiled {span ts : Stream} {ρ σ : Env} {children : List Node} {rhs : Node}
    {opts : Options} {path : List Nat} {tail : Bool}
    (valid : validIdentifier true true (.production .IdentifierReference span ρ children) = true)
    (stored : identifierStringValue (.production .IdentifierReference span ρ children) = some s)
    (allowed : s ≠ lit "eval" ∧ s ≠ lit "arguments")
    (word : spelling token = [61]) (rhsKind : rhs.symbol = some .AssignmentExpression)
    (right : compile r opts rhs (2::path) (ModuleBody.cfg r) false = .ok (.expr y)) :
    ∃ result : Syntax.Expr, compile r opts
      (AssignmentAudit.tree ts σ (identifierTree span ρ children) (.terminal token) rhs)
      path (ModuleBody.cfg r) tail = .ok (.expr result) ∧
      ∀ δ h final out env ctx, Imported h env s →
        h.contexts.head? = some ctx → ctx.lexical = some env →
        (∀ after v, namedRight δ r s y h after (.ok v) → Imported after env s) →
        (Runs δ h (result.eval r) final out ↔
          (∃ e, namedRight δ r s y h final (.error e) ∧ out = .error e) ∨
          (∃ v, namedRight δ r s y h final (.ok v) ∧ out = .error (.fault .typeError))) := by
  obtain ⟨result,translation,_,_,_,exactly⟩ :=
    AssignmentAudit.identifier (cfg := ModuleBody.cfg r) (ts := ts) (env := σ) (tail := tail)
      valid stored (fun _ => allowed) (.plain word) rhsKind right
  refine ⟨result,translation,?_⟩
  intro δ h final out env ctx here top lex stable
  rw [exactly]
  rcases out with err|(_|_) <;> simp only [asOperand,show (ModuleBody.cfg r).strict = true from rfl, imported_plain here top lex stable]
  all_goals simp

def resolveImport (target : ModuleId) : ImportName → Program ResolvedBinding
  | .namespaceObject => pure ⟨target,.namespaceObject⟩
  | .named n => resolveModuleBinding target n

/-- Resolution may send a named import to a namespace object through
a re-export, so the final branch is determined by the resolved name. -/
theorem install_named {target : ModuleId} {entry : ImportEntry} {mid : Heap} {m : ModuleEnv}
    (loaded : getImportedModule imports entry.request = some target)
    (resolved : Runs δ h (resolveImport target entry.importName) mid (.ok ⟨owner,.named n⟩))
    (here : mid.envs env = some (.module m)) (free : m.hasBinding entry.localName = false) :
    ∃ after, Runs δ h (instantiateImport r env imports entry) after (.ok ()) ∧
      Imported after env entry.localName := by
  let fresh := m.createImportBinding entry.localName owner n free
  refine ⟨EnvironmentRecords.store mid env (.module fresh),?_,?_⟩
  · simp only [instantiateImport,Bind.bind,required_iff,loaded,Option.some.injEq]
    refine ⟨_,rfl,?_⟩
    cases imp : entry.importName <;> rw [imp] at resolved <;> apply Runs.bind_normal resolved
    all_goals exact (install_import here free).mpr ⟨rfl,rfl⟩
  · exact .indirect at_store (imported_slots (modId := owner) (sourceName := n) free).1

theorem install_namespace {target : ModuleId} {entry : ImportEntry} {mid post : Heap} {m : ModuleEnv}
    (loaded : getImportedModule imports entry.request = some target)
    (resolved : Runs δ h (resolveImport target entry.importName) mid (.ok ⟨owner,.namespaceObject⟩))
    (namespaceRun : Runs δ mid (getModuleNamespace r owner) post (.ok ns))
    (here : post.envs env = some (.module m)) (free : m.hasBinding entry.localName = false) :
    ∃ after, Runs δ h (instantiateImport r env imports entry) after (.ok ()) ∧
      Imported after env entry.localName := by
  simp only [ModuleEnv.hasBinding,Declarative.hasBinding,Bool.or_eq_false_iff,
    Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at free
  let c := Container.module m
  let name := entry.localName
  let pending := m.toDeclarative.put name (some ⟨.immutableBinding true,none⟩)
  let updated := pending.put name (some ⟨.immutableBinding true,some (.object ns)⟩)
  let allocated := EnvironmentRecords.store post env (c.embed pending)
  have alloc : Runs δ post (createBinding env name (.immutableBinding true)) allocated (.ok ()) :=
    (Container.create_iff (c := c) (n := name) (d := m.toDeclarative) here free.1 free.2).mpr ⟨rfl,rfl⟩
  have slot : pending.bindings name = some ⟨.immutableBinding true,none⟩ := by
    simp [pending,Declarative.put]
  refine ⟨EnvironmentRecords.store allocated env (c.embed updated),?_,?_⟩
  · simp only [instantiateImport,Bind.bind,required_iff,loaded,Option.some.injEq]
    refine ⟨_,rfl,?_⟩
    cases imp : entry.importName <;> rw [imp] at resolved <;> apply Runs.bind_normal resolved
    all_goals apply Runs.bind_normal namespaceRun
    all_goals apply Runs.bind_normal alloc
    all_goals exact (Container.initialize_iff (n := name) (c := c) at_store free.1 slot).mpr ⟨rfl,rfl⟩
  · exact .namespaceObject (m := {m with toDeclarative := updated}) (ns := ns) at_store
      free.1 (by simp [updated,Declarative.put,name])

end Ecma262.Runtime.ModuleEarlyAudit
