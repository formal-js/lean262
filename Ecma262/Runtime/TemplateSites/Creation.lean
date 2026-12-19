module

public import Ecma262.Runtime.TemplateSites.Origins
public import Ecma262.Runtime.FunctionDefinitionAudit.Create
public import Ecma262.Runtime.ReferenceRecords.Private

@[expose] public section

namespace Ecma262.Runtime.TemplateSites
open Grammar TemplateAudit ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {δ : Dispatch} {h mid final : Heap} {ctx : ExecutionContext} {site : TemplateSite}
    {fn home : ObjectId} {slots : FunctionSlots} {path : List Nat} {flags : SourceFlags}
    {params body : Node}

/-- Function, AsyncFunction, GeneratorFunction and AsyncGeneratorFunction
constructors use the pathless branch. A template inside a parameter
default alone is sufficient to allocate a new root. -/
theorem dynamic_function
    (has : (params.contains .TemplateLiteral || body.contains .TemplateLiteral) = true)
    (made : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto source params body strict lexicalThis env priv asynchronous none flags)
      final (.ok fn)) :
    ∃ creator cell slots, h.contexts.head? = some creator ∧ h.objects fn = none ∧
      final.objects fn = some cell ∧ cell.realm = some creator.realm ∧
      cell.flavor = .function slots ∧ slots.site = ⟨fresh h,[]⟩ ∧
      final.dynamicRootCount = h.dynamicRootCount + 1 := by
  unfold ordinaryFunctionCreate at made
  obtain ⟨creator,top,rest⟩ := EnvironmentRecords.context_iff.mp made
  dsimp only at rest
  rw [ite_eq_left has] at rest
  obtain ⟨_,_,root,tail⟩ := SourceSuccess.bind_ok rest
  obtain ⟨rfl,eq⟩ := (dynamic _ _ _ _).mp root
  cases eq
  dsimp only [Program.bind,pure,Bind.bind,Program.done] at tail
  cases tail with
  | step exec more =>
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence exec
    dsimp only [Program.bind] at more
    obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp more
    obtain ⟨obj,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    obtain ⟨_,_,length,ret⟩ := Conventions.steps_iff.mp tail
    unfold setFunctionLength definePropertyOrThrow checkSuccess at length
    obtain ⟨_,_,changed,check⟩ := Conventions.steps_iff.mp length
    obtain ⟨_,_,live,dispatch,update⟩ := Conventions.method_iff.mp changed
    rw [Heap.get_set] at live
    cases live
    simp only [ecmaDispatch,functionBody,ordinaryBody,Option.some.injEq] at dispatch
    cases dispatch
    obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff (Heap.get_set ..) _).mp update
    cases check
    cases ret
    exact ⟨creator,_,_,top,free,Heap.get_set ..,rfl,rfl,rfl,rfl⟩

structure Captured (h : Heap) (fn : ObjectId) (ctx : ExecutionContext) (path : List Nat) : Prop where
  stored : ∃ cell slots, h.objects fn = some cell ∧ cell.realm = some ctx.realm ∧
    cell.flavor = .function slots ∧ slots.site = key ctx path

theorem closure (made : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto source params body strict lexicalThis env priv asynchronous (some path) flags)
      final (.ok fn)) (top : h.contexts.head? = some ctx) :
    Captured final fn ctx path := by
  obtain ⟨creator,_,_,found,_,rest⟩ := capture made
  cases Option.some.inj (found.symm.trans top)
  exact ⟨_,_,rest⟩

theorem Captured.method (stored : Captured h fn ctx path)
    (run : Runs δ h (makeMethod fn home) final (.ok ())) : Captured final fn ctx path := by
  obtain ⟨cell,slots,live,realm,flavor,site⟩ := stored.stored
  unfold makeMethod at run
  obtain ⟨_,_,get,put⟩ := SourceSuccess.bind_ok run
  obtain ⟨_,here,rfl,eq⟩ := EnvironmentRecords.issued get
  cases eq
  rw [live] at here
  cases here
  change ReferenceRecords.run δ (write _ _) _ _ _ at put
  rw [run_write] at put
  obtain ⟨_,rfl,_⟩ := put
  exact ⟨_,slots,Heap.get_set ..,realm,flavor,site⟩

theorem Captured.field (stored : Captured h fn ctx path)
    (run : Runs δ h (setClassFieldInitializerName fn name) final (.ok ())) :
    Captured final fn ctx path := by
  obtain ⟨cell,slots,live,realm,flavor,site⟩ := stored.stored
  unfold setClassFieldInitializerName at run
  obtain ⟨_,_,get,put⟩ := SourceSuccess.bind_ok run
  obtain ⟨_,here,rfl,eq⟩ := EnvironmentRecords.issued get
  cases eq
  rw [live] at here
  cases here
  simp only [flavor] at put
  change ReferenceRecords.run δ (write _ _) _ _ _ at put
  rw [run_write] at put
  obtain ⟨_,rfl,_⟩ := put
  exact ⟨_,_,Heap.get_set ..,realm,rfl,site⟩

theorem class_closure (made : Runs (ecmaDispatch initial opts host policy) h
    (classElementClosure home body path flags) final (.ok fn))
    (top : h.contexts.head? = some ctx) : Captured final fn ctx path := by
  unfold classElementClosure at made
  obtain ⟨_,_,tail⟩ := EnvironmentRecords.context_iff.mp made
  obtain ⟨_,_,work⟩ := EnvironmentRecords.required_iff.mp tail
  obtain ⟨_,_,created,next⟩ := SourceSuccess.bind_ok work
  obtain ⟨_,_,method,done⟩ := SourceSuccess.bind_ok next
  cases done
  exact (closure created top).method method

theorem static_block (made : Runs (ecmaDispatch initial opts host policy) h
    (classStaticBlockDefinitionEvaluation home body path flags) final (.ok result))
    (top : h.contexts.head? = some ctx) : Captured final result.bodyFunction ctx path := by
  unfold classStaticBlockDefinitionEvaluation at made
  obtain ⟨_,_,created,done⟩ := SourceSuccess.bind_ok made
  cases done
  exact class_closure created top

theorem field (made : Runs (ecmaDispatch initial opts host policy) h
    (classFieldDefinitionEvaluation home name (some body) path flags) final (.ok result)) :
    ∃ after k creator fn, Runs (ecmaDispatch initial opts host policy) h name after (.ok k) ∧
      after.contexts.head? = some creator ∧ result = ⟨k,some fn⟩ ∧ Captured final fn creator path := by
  unfold classFieldDefinitionEvaluation at made
  obtain ⟨_,k,keyRun,work⟩ := SourceSuccess.bind_ok made
  obtain ⟨_,fn,created,next⟩ := SourceSuccess.bind_ok work
  obtain ⟨_,_,label,done⟩ := SourceSuccess.bind_ok next
  cases done
  have copy := created
  unfold classElementClosure at copy
  obtain ⟨creator,top,_⟩ := EnvironmentRecords.context_iff.mp copy
  exact ⟨_,k,creator,fn,keyRun,top,rfl,(class_closure created top).field label⟩

theorem method {t : OrdinaryFunctionSyntax} {name : MethodName}
    (made : Runs (ecmaDispatch initial opts host policy) h
      (createMethodClosure t name home asynchronous proto) final (.ok result)) :
    ∃ after creator, Runs (ecmaDispatch initial opts host policy) h name.evaluate after (.ok result.key) ∧
      after.contexts.head? = some creator ∧ Captured final result.closure creator t.path := by
  unfold createMethodClosure at made
  obtain ⟨_,k,keyRun,work⟩ := SourceSuccess.bind_ok made
  obtain ⟨_,top,tail⟩ := EnvironmentRecords.context_iff.mp work
  obtain ⟨_,_,alloc⟩ := EnvironmentRecords.required_iff.mp tail
  obtain ⟨_,fn,created,next⟩ := SourceSuccess.bind_ok alloc
  obtain ⟨_,_,set,done⟩ := SourceSuccess.bind_ok next
  cases done
  exact ⟨_,_,keyRun,top,(closure created top).method set⟩

theorem generator {t : OrdinaryFunctionSyntax}
    (made : Runs (ecmaDispatch initial opts host policy) h
      (createGeneratorClosure r t env priv) final (.ok fn))
    (top : h.contexts.head? = some ctx) : Captured final fn ctx t.path :=
  closure made top

/-- The path comes from the defining syntax. Re-entering the function
cannot substitute a calling realm, calling script or new object identity. -/
theorem Captured.entry {cell : Cell} {active : ExecutionContext}
    (captured : Captured h fn ctx path)
    (found : h.objects fn = some cell) (flavor : cell.flavor = .function slots)
    (realm : cell.realm = some r)
    (ran : Runs δ mid (prepareForOrdinaryCall r fn slots target) final (.ok active)) :
    active.realm = ctx.realm ∧ active.templateRoot = ctx.templateRoot ∧ slots.site.path = path := by
  obtain ⟨_,_,here,owner,kind,site⟩ := captured.stored
  rw [found] at here
  cases here
  rw [realm] at owner
  rw [flavor] at kind
  cases kind
  have entered := restore ran
  exact ⟨entered.1.trans (Option.some.inj owner),by rw [entered.2,site];rfl,by rw [site];rfl⟩

/-- Parameters, function code and computed method keys are translated
at offsets 0, 1 and 2 respectively. The following comparison applies
to any two distinct child offsets, including module-item indices. -/
theorem branches (ctx : ExecutionContext) (base left right : List Nat) (ne : i ≠ j) :
    key ctx (left ++ i :: base) ≠ key ctx (right ++ j :: base) :=
  fun eq => paths base left right ne (congrArg TemplateSite.path eq)

theorem reentry {first second : ExecutionContext} {other : FunctionSlots} {g : ObjectId}
    {cell cell' : Cell} {h' mid' final' : Heap}
    (one : Captured h fn ctx path) (two : Captured h' g ctx path)
    (found : h.objects fn = some cell) (flavor : cell.flavor = .function slots)
    (owner : cell.realm = some r)
    (found' : h'.objects g = some cell') (flavor' : cell'.flavor = .function other)
    (owner' : cell'.realm = some s)
    (a : Runs δ mid (prepareForOrdinaryCall r fn slots target) final (.ok first))
    (b : Runs δ mid' (prepareForOrdinaryCall s g other target') final' (.ok second))
    (sub : List Nat) (i : Nat) :
    first.realm = second.realm ∧
      key first (sub ++ i :: slots.site.path) = key second (sub ++ i :: other.site.path) := by
  obtain ⟨r1,t1,p1⟩ := one.entry found flavor owner a
  obtain ⟨r2,t2,p2⟩ := two.entry found' flavor' owner' b
  exact ⟨r1.trans r2.symm,by rw [key,key,t1,t2,p1,p2]⟩

end Ecma262.Runtime.TemplateSites
