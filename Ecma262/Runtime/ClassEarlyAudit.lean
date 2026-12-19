module

public import Ecma262.Grammar.ClassEarlyAudit
public import Ecma262.Runtime.ClassAudit.Source
public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.EnvironmentRecords.Private
public import Ecma262.Runtime.ExpressionCoverage.Classes.Static
public import Ecma262.Runtime.SuperAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassEarlyAudit
open Grammar Grammar.Classes Grammar.ClassEarlyAudit Grammar.SourceCode
open AnnexC StrictMode EnvironmentRecords
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {tree tail body x : Node} {src : Source} {path : List Nat}
  {entry : Entry} {features : Features} {ts : Stream} {ρ : Env} {xs : List Node}
  {outer : Option PrivateEnv} {env : PrivateEnv} {name : JSString}

/-- At any class tail reached through the real accepted-source traversal
there is an audit of its body, independently of the surrounding mode. -/
theorem accepted (ok : Accepted entry features src tree)
    (seen : occurrence tree path = some tail) (tag : tail.symbol = some .ClassTail)
    (found : child tail .ClassBody = some body) : Rules tail body := by
  apply (rules_iff found).mp
  obtain ⟨_,query⟩ := ExpressionCoverage.Classes.mode_at seen (entry.origin.initial tree) false
  have h := (CheckedTree.of_accepted ok).checks
  have complete := ok.parsed.complete
  unfold checkTreeMode at h
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at h
  have guard := checked_at h.2.2 seen query
  rw [tag] at guard
  change (if validClassTail tail then (.ok () : ModuleResult Unit) else .error .syntaxError) = _ at guard
  split at guard
  · assumption
  · contradiction

/-- In addition to the eight class-specific tests, a static block starts
a fresh jump-target scope. An enclosing loop or switch cannot legitimize
a bare continue or break in this block. -/
theorem block_nesting (ok : Accepted entry features src tree)
    (seen : occurrence tree path = some x) (tag : x.symbol = some .ClassStaticBlockBody) :
    Labels.inspect .nesting x {} = false := by
  have h := (CheckedTree.of_accepted ok).checks
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at h
  simp only [stable,complete,ite_true,sequence_ok] at h
  have stmt := h.2.1
  unfold validStatements at stmt
  simp only [stable,complete,ite_true] at stmt
  obtain ⟨_,query⟩ := ExpressionCoverage.Classes.mode_at seen
    (entry.origin.initial tree || (entry.config features).moduleGoal || hasUseStrictDirective tree) false
  have here := (sequence_ok _ _).mp (checked_at stmt seen query) |>.2
  rw [tag] at here
  simp only at here
  split at here
  · rename_i labels
    have all := (Bool.and_eq_true_iff.mp labels).1
    exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp all).2
  · split at here <;> contradiction

theorem closed_script (ok : Accepted .script features src tree) : ∀ key, ¬Free tree key :=
  (closed_iff _).mp (SuperAudit.script ok).2.2.2

theorem closed_module (ok : Accepted .module features src tree) : ∀ key, ¬Free tree key :=
  (closed_iff _).mp (SuperAudit.module ok).2.2.2

/-- Membership of a description, without assuming environment uniqueness
or any lack of shadowing, is exactly existence of a first matching name
in the innermost enclosing private environment that supplies one. -/
theorem description_iff (env : PrivateEnv) (s : JSString) :
    s ∈ privateDescriptions env ↔ ∃ p, PrivateLookup s env p := by
  simp only [← private_iff]
  induction env with
  | root => simp [privateDescriptions,PrivateEnv.resolve]
  | scope out names ih =>
    rw [privateDescriptions,List.mem_append,ih,PrivateEnv.resolve]
    cases found : names.find? (·.description == s) with
    | some p =>
      have yes := List.find?_some (p := fun n : PrivateName => n.description == s) found
      exact ⟨fun _ => ⟨p,rfl⟩,fun _ => .inl
        (List.mem_map.mpr ⟨p,List.mem_of_find?_eq_some found,beq_iff_eq.mp yes⟩)⟩
    | none =>
      have miss : s ∉ names.map PrivateName.description := by
        intro present
        obtain ⟨p,m,same⟩ := List.mem_map.mp present
        exact (List.find?_eq_none.mp found) p m (beq_iff_eq.mpr same)
      rw [or_iff_right miss]
      rfl

def Resolves (env : PrivateEnv) (tree : Node) : Prop :=
  ∀ key, Free tree key → ∃ s p, key = some s ∧ PrivateLookup s env p

/-- Unlike ParseScript and ParseModule, direct eval is allowed to have free
private references. The check that actually runs at instantiation resolves
them against the caller's environment. -/
theorem eval_iff (tree : Node) (outer : Option PrivateEnv) :
    privateIdentifiersValid tree outer = true ↔ Resolves (outer.getD .root) tree := by
  simp only [privateIdentifiersValid,scope_iff,Bound,description_iff,Resolves]
  constructor
  · intro ok name use
    obtain ⟨s,⟨p,lookup⟩,eq⟩ := ok name use
    exact ⟨s,p,eq,lookup⟩
  · intro ok name use
    obtain ⟨s,p,eq,lookup⟩ := ok name use
    exact ⟨s,⟨p,lookup⟩,eq⟩

theorem eval_unbound (missing : ¬Resolves (outer.getD .root) tree)
    (r : Realm) (script : BodyCode) (vars lex : EnvId) (strict legacyCatch : Bool) :
    evalDeclarationInstantiation r tree script vars lex outer strict legacyCatch =
      (do unless strict do
            checkEvalConflicts r vars lex (script.variables.flatMap VarScoped.names) legacyCatch
          Program.raise .syntaxError) := by
  have failed := Bool.eq_false_iff.mpr (mt (eval_iff tree outer).mp missing)
  simp only [evalDeclarationInstantiation,failed,Bool.false_eq_true,ite_false]

/-- The dynamic private scope contains exactly the descriptions visible
to the ClassBody early-error algorithm. The runtime scope lists new names
before outer ones and allocates one name per getter/setter pair. The
early-error operation instead appends all declarations to the outer list. -/
theorem scope_membership {δ : Dispatch} {h final : Heap} {cls : ClassSyntax}
    (kind : body.symbol = some .ClassBody)
    (order : cls.elements.map ClassElementSyntax.node = classElements body)
    (run : Runs δ h (ClassDefinition.privateScope outer cls) final (.ok env)) :
    ∀ s, s ∈ privateDescriptions env ↔
      s ∈ privateDescriptions (outer.getD .root) ++ privateBoundIdentifiers body := by
  obtain ⟨_,eq⟩ := (ClassAudit.Private.run_scope outer cls).mp run
  cases eq
  intro s
  rw [privateDescriptions,List.mem_append,List.mem_append,
    (ClassAudit.Private.fresh_names _ _).2 s,ClassAudit.descriptions_match body kind order]
  exact or_comm

theorem class_scope_iff {δ : Dispatch} {h final : Heap} {cls : ClassSyntax}
    (order : cls.elements.map ClassElementSyntax.node =
      classElements (.production .ClassBody ts ρ xs))
    (run : Runs δ h (ClassDefinition.privateScope outer cls) final (.ok env)) :
    privateIdentifiersValid (.production .ClassBody ts ρ xs) outer = true ↔
      ∀ x ∈ xs, Resolves env x := by
  have scope := body_scope ts ρ xs (privateDescriptions (outer.getD .root))
  dsimp only at scope
  rw [privateIdentifiersValid,scope]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← congr_scope (scope_membership (body := .production .ClassBody ts ρ xs) rfl order run)]
  exact eval_iff x (some env)

/-- This is a test of reference construction at the entry environment,
not an assertion that every reference is evaluated, or that the base
object has the private brand. The latter is checked separately at use. -/
theorem references_iff {δ : Dispatch} {h : Heap} {ctx : ExecutionContext}
    (top : h.contexts.head? = some ctx) (installed : ctx.privateEnv = some env)
    (base : Value) (tree : Node) :
    Resolves env tree ↔
      ∀ key, Free tree key → ∃ s p, key = some s ∧
        Runs δ h (makePrivateReference base s) h
          (.ok ⟨.property base (.inr p) none,true⟩) := by
  constructor
  · intro ok key use
    obtain ⟨s,p,eq,hit⟩ := ok _ use
    exact ⟨s,p,eq,private_reference_iff.mpr ⟨ctx,env,p,top,installed,hit,rfl,rfl⟩⟩
  · intro ok key use
    obtain ⟨s,p,eq,runs⟩ := ok _ use
    obtain ⟨c,e,n,head,slot,hit,_⟩ := private_reference_iff.mp runs
    cases Option.some.inj (head.symm.trans top)
    cases Option.some.inj (slot.symm.trans installed)
    exact ⟨s,n,eq,hit⟩

/-- For the single ClassElementList in a ClassBody, the early-error test
matches reference availability in the actual installed private scope.
All free names of the list, including those used by nested classes in
their heritage, must be supplied by this scope or an outer one. -/
theorem body_references {δ : Dispatch} {h final current : Heap} {cls : ClassSyntax}
    {ctx : ExecutionContext} (base : Value)
    (order : cls.elements.map ClassElementSyntax.node =
      classElements (.production .ClassBody ts ρ [x]))
    (run : Runs δ h (ClassDefinition.privateScope outer cls) final (.ok env))
    (top : current.contexts.head? = some ctx) (installed : ctx.privateEnv = some env) :
    privateIdentifiersValid (.production .ClassBody ts ρ [x]) outer = true ↔
      ∀ key, Free x key → ∃ s p, key = some s ∧
        Runs δ current (makePrivateReference base s) current
          (.ok ⟨.property base (.inr p) none,true⟩) := by
  rw [class_scope_iff order run,← references_iff top installed]
  simp

/-- Newly introduced descriptions shadow outer names. Every other name
retains its original identity. The conclusion uses the fresh allocation
counter of the actual run, with no assumption that outer names differ. -/
theorem resolution {δ : Dispatch} {h final : Heap} {cls : ClassSyntax}
    (kind : body.symbol = some .ClassBody)
    (order : cls.elements.map ClassElementSyntax.node = classElements body)
    (run : Runs δ h (ClassDefinition.privateScope outer cls) final (.ok env)) (s : JSString) :
    (s ∈ privateBoundIdentifiers body →
      ∃ p, env.resolve s = some p ∧ p.description = s ∧
        h.nextPrivateName ≤ p.id ∧ p.id < final.nextPrivateName) ∧
    (s ∉ privateBoundIdentifiers body → env.resolve s = (outer.getD .root).resolve s) := by
  have lower (xs : List JSString) (next : Nat) (acc : List PrivateName)
      (le : h.nextPrivateName ≤ next)
      (old : ∀ p ∈ acc, h.nextPrivateName ≤ p.id) :
      ∀ p ∈ (ClassAudit.Private.assign xs next acc).2, h.nextPrivateName ≤ p.id := by
    induction xs generalizing next acc with
    | nil => exact old
    | cons d xs ih =>
      rw [ClassAudit.Private.assign]
      split
      · exact ih next acc le old
      · apply ih _ _ (Nat.le_succ_of_le le)
        intro p mem
        rcases List.mem_append.mp mem with a|b
        · exact old _ a
        · cases List.mem_singleton.mp b; exact le
  obtain ⟨eqHeap,eq⟩ := (ClassAudit.Private.run_scope outer cls).mp run
  rw [ClassAudit.descriptions_match body kind order] at eqHeap eq
  cases eq; subst final
  let ds := privateBoundIdentifiers body
  let ns := (ClassAudit.Private.assign ds h.nextPrivateName []).2
  obtain ⟨unique,mem⟩ := ClassAudit.Private.fresh_names ds h.nextPrivateName
  rw [PrivateEnv.resolve]
  cases found : ns.find? (·.description == s) with
  | none =>
    constructor
    · intro present
      obtain ⟨p,m,v⟩ := List.mem_map.mp ((mem s).mpr present)
      exact ((List.find?_eq_none.mp found) p m (beq_iff_eq.mpr v)).elim
    · intro _; rfl
  | some p =>
    have m := List.mem_of_find?_eq_some found
    have v := beq_iff_eq.mp (List.find?_some (p := fun n : PrivateName => n.description == s) found)
    exact ⟨fun _ => ⟨p,rfl,v,lower ds _ [] (Nat.le_refl _) (by simp) _ m,unique.bounded _ m⟩,
      fun absent => (absent ((mem s).mp (List.mem_map.mpr ⟨p,m,v⟩))).elim⟩

end Ecma262.Runtime.ClassEarlyAudit
