module

public import Ecma262.Runtime.FunctionDefinitionAudit.Reentry
public import Ecma262.Runtime.FunctionAudit

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open EnvironmentRecords (store Container at_store)
variable {initial : Realm} {opts : Options} {host : Host} {policy : Option Sort.Policy}
  {h mid final : Heap} {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax}
  {outer env : EnvId} {fn : ObjectId} {s : JSString} {record : Declarative}

/-- The lowered declaration. -/
def factoryDecl (t : OrdinaryFunctionSyntax) (name : Option JSString) : IR.FunctionDecl :=
  .ordinary t (name.getD moduleDefault)

def factory (t : OrdinaryFunctionSyntax) (name : Option JSString) : FunctionAudit.Factory :=
  instantiateOrdinaryFunctionDeclaration t (.inl (.str (name.getD moduleDefault)))

theorem factory_eq (t : OrdinaryFunctionSyntax) (name : Option JSString) :
    (factoryDecl t name).instantiate = factory t name := rfl

theorem declaration_views (t : OrdinaryFunctionSyntax) (name : Option JSString) (legacy : Bool) :
    let decl := declare t name legacy
    let bound := name.getD syntheticDefault
    decl.variables = [.function bound (factoryDecl t name)] ∧
      functionsToInitialize (decl.variables.map IR.VarDecl.denote) = [(bound,factory t name)] ∧
      blockDecls decl = [.function bound (factoryDecl t name)] ∧
      decl.code = if legacy then .legacyFunction t.path bound else .empty :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem selected (t : OrdinaryFunctionSyntax) (name : Option JSString) (latter : List VarScoped)
    (first : List VarScoped)
    (last : ∀ make, VarScoped.function (name.getD syntheticDefault) make ∉ latter) :
    (name.getD syntheticDefault,factory t name) ∈
      functionsToInitialize (first ++ (declare t name legacy).variables.map IR.VarDecl.denote ++ latter) := by
  apply (FunctionAudit.selected_iff ..).mpr
  exact ⟨first,latter,List.append_assoc ..,last⟩

theorem declaration_evaluation (top : h.contexts.head? = some ctx)
    (absent : legacy = true → ctx.legacyFunctions.contains t.path = false) (name : Option JSString) :
    Runs δ h ((declare t name legacy).run r) final out ↔ final = h ∧ out = .ok (.normal none) := by
  cases legacy
  · exact EnvironmentRecords.finish_iff
  change Runs _ _ (Runtime.LegacyFunctions.evaluate _ _) _ _ ↔ _
  unfold Runtime.LegacyFunctions.evaluate
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,run⟩
    cases Option.some.inj (eq.symm.trans top)
    rw [absent rfl] at run
    exact EnvironmentRecords.finish_iff.mp run
  · rintro ⟨rfl,rfl⟩
    refine ⟨ctx,top,?_⟩
    rw [absent rfl]
    exact .done

def reserve (record : Declarative) (s : JSString) :=
  record.put s (some ⟨.mutableBinding false,none⟩)

def blockScope (h : Heap) (env : EnvId) (record : Declarative) (s : JSString) :=
  store h env (.declarative (reserve record s))

def blockFilled (record : Declarative) (s : JSString) (fn : ObjectId) :=
  (reserve record s).put s (some ⟨.mutableBinding false,some (.object fn)⟩)

/-- A block-enclosed declaration captures the block's new mutable
binding. The private environment is taken from the executing context. -/
theorem block_binding (top : h.contexts.head? = some ctx)
    (live : h.envs env = some (.declarative record)) (free : record.bindings s = none)
    (built : Built (blockScope h env record s) ctx t (.inl (.str s)) env ctx.privateEnv fn mid)
    (legacy web : Bool) :
    Runs (ecmaDispatch initial opts host policy) h
      (blockDeclarationInstantiation env ((blockDecls (declare t (some s) legacy)).map IR.BlockDecl.denote) web)
      (store mid env (.declarative (blockFilled record s fn))) (.ok ()) := by
  have make : Runs (ecmaDispatch initial opts host policy) (blockScope h env record s)
      (factory t (some s) env ctx.privateEnv) mid (.ok fn) :=
    (declaration_iff (h := blockScope h env record s) top t _ _ _).mpr ⟨fn,built,rfl⟩
  have present : mid.envs env = some (.declarative (reserve record s)) := by
    rw [built.envs]
    exact at_store
  have binding : (reserve record s).bindings s = some ⟨.mutableBinding false,none⟩ :=
    by simp [reserve,Declarative.put]
  have init : Runs (ecmaDispatch initial opts host policy) mid
      (initializeBinding env s (.object fn)) (store mid env (.declarative (blockFilled record s fn))) (.ok ()) :=
    (Container.initialize_iff (c := .plain) (d := reserve record s) present trivial binding).mpr ⟨rfl,rfl⟩
  have create : Runs (ecmaDispatch initial opts host policy) h
      (createBinding env s (.mutableBinding false)) (blockScope h env record s) (.ok ()) :=
    (Container.create_iff (c := .plain) (d := record) live trivial free).mpr ⟨rfl,rfl⟩
  change Runs _ _ (blockDeclarationInstantiation env [.function s (factory t (some s))] web) _ _
  unfold blockDeclarationInstantiation
  apply EnvironmentRecords.context_iff.mpr
  refine ⟨ctx,top,?_⟩
  simp only [List.forIn_cons,List.forIn_nil,Bind.bind,Program.bind_assoc]
  refine .step (.readEnv live) ?_
  have missing : record.hasBinding s = false := by simp [Declarative.hasBinding,free]
  dsimp only [Program.bind]
  rw [missing,Bool.and_false]
  simp only [Bool.false_eq_true,ite_false,Program.bind_assoc]
  refine Conventions.steps_iff.mpr ⟨_,_,create,?_⟩
  iterate 2 refine Conventions.steps_iff.mpr ⟨_,_,.done,?_⟩
  refine Conventions.steps_iff.mpr ⟨_,_,make,?_⟩
  refine .step (.readEnv present) ?_
  dsimp only [Program.bind]
  rw [binding]
  simp only [Option.bind_some,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false,Program.bind_assoc]
  exact Conventions.steps_iff.mpr ⟨_,_,init,.done⟩

end Ecma262.Runtime.FunctionDefinitionAudit
