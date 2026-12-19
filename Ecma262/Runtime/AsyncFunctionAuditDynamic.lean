module

public import Ecma262.Runtime.AsyncFunctionAuditDispatch
public import Ecma262.Runtime.FunctionDefinitionAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open Grammar Grammar.SourceCode FunctionDefinitionAudit DynamicAudit
open SourceSuccess (bind_ok)
open PromiseAudit (entered active)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r caller : Realm} {h f after : Heap} {o fn target : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx : ExecutionContext} {source : JSString} {p b : Node}

def syntaxOf (source : JSString) (p b : Node) : OrdinaryFunctionSyntax :=
  ⟨UTF16.stringToCodePoints source,p,b,hasUseStrictDirective b,true,[],{}⟩

def reserve (p b : Node) : Program Nat :=
  if p.contains .TemplateLiteral || b.contains .TemplateLiteral then freshTemplateRoot else pure 0

def install (r : Realm) (ctx : ExecutionContext) (parent : ObjectId) (t : OrdinaryFunctionSyntax) :
    Program ObjectId := do
  let origin := getActiveScriptOrModule (← Program.issue .contexts)
  let slot : FunctionSlots :=
    {sourceFlags := t.sourceFlags,sourceText := t.source,params := t.params,code := t.body,
      strict := t.strict,thisMode := if t.strict then .strict else .global,scope := r.globalEnv,
      privateEnv := none,origin,asynchronous := t.asynchronous,site := ⟨ctx.templateRoot,t.path⟩}
  let fn ← alloc {base := Ordinary.create (some parent),realm := some ctx.realm,callable := true,
                  flavor := .function slot}
  setFunctionLength fn (Number.ofInt (expectedArgumentCount t.params))
  return fn

theorem install_iff (r : Realm) (ctx : ExecutionContext) (parent : ObjectId)
    (t : OrdinaryFunctionSyntax) :
    Runs (ecmaDispatch caller opts host policy) h (install r ctx parent t) f (.ok o) ↔
      h.objects o = none ∧ f = created h ctx t parent false r.globalEnv none o := by
  constructor
  · intro run
    cases run with
    | step exec more =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence exec
      dsimp only [Program.bind] at more
      obtain ⟨_,_,allocation,tail⟩ := Conventions.steps_iff.mp more
      obtain ⟨fn,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp allocation
      obtain ⟨_,_,length,ret⟩ := Conventions.steps_iff.mp tail
      unfold setFunctionLength definePropertyOrThrow checkSuccess at length
      obtain ⟨_,_,changed,check⟩ := Conventions.steps_iff.mp length
      obtain ⟨cell,body,live,dispatch,update⟩ := Conventions.method_iff.mp changed
      rw [Heap.get_set] at live
      cases live
      simp only [ecmaDispatch,functionBody,ordinaryBody,Option.some.injEq] at dispatch
      cases dispatch
      obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff (Heap.get_set ..) _).mp update
      cases check
      cases ret
      exact ⟨free,rfl⟩
  · rintro ⟨free,rfl⟩
    exact .step .contexts (.step (.alloc free)
      (.step (.invoke (Heap.get_set ..) rfl (.step (.write (Heap.get_set ..)) .done)) .done))

private theorem split_create (r : Realm) (source : JSString) (p b : Node) (parent : ObjectId) :
    ordinaryFunctionCreate parent (UTF16.stringToCodePoints source) p b
      (hasUseStrictDirective b) false r.globalEnv none true = (do
      let ctx ← currentContext
      let root ← reserve p b
      install r {ctx with templateRoot := root} parent (syntaxOf source p b)) := by
  unfold ordinaryFunctionCreate reserve
  simp only [Bind.bind]
  apply congrArg (Program.bind _)
  funext ctx
  split <;> rfl

def generated (r : Realm) (h : Heap) (ctx : ExecutionContext) (parent : ObjectId)
    (t : OrdinaryFunctionSyntax) : Cell :=
  ArrowAudit.named (functionCell h ctx t parent false r.globalEnv none) (lit "anonymous")

def initialized (r : Realm) (h : Heap) (ctx : ExecutionContext) (parent : ObjectId)
    (t : OrdinaryFunctionSyntax) (o : ObjectId) : Heap :=
  (created h ctx t parent false r.globalEnv none o).set o (generated r h ctx parent t)

/-- Prototype lookup can run arbitrary code. The current context and template
site allocation are observed afterwards, immediately before the fresh function
is allocated. All three writes, including enumeration updates, are retained. -/
def Creation (δ : Dispatch) (r : Realm) (h : Heap) (target : ObjectId) (source : JSString)
    (p b : Node) (o : ObjectId) (f : Heap) : Prop :=
  ∃ mid parent ctx start site,
    Runs δ h (getPrototypeFromConstructor r target Realm.asyncFunctionProto) mid (.ok parent) ∧
    mid.contexts.head? = some ctx ∧ Runs δ mid (reserve p b) start (.ok site) ∧
    start.objects o = none ∧
    f = initialized r start {ctx with templateRoot := site} parent (syntaxOf source p b) o

theorem creation_iff :
    Runs (ecmaDispatch caller opts host policy) h
      (instantiate .asynchronous r target source p b) f (.ok o) ↔
    Creation (ecmaDispatch caller opts host policy) r h target source p b o f := by
  unfold instantiate
  simp only [asyncMode,generator,Bool.false_eq_true,ite_false,ite_true,split_create]
  constructor
  · intro run
    obtain ⟨mid,parent,lookup,rest⟩ := bind_ok run
    obtain ⟨named,fn,creation,rest⟩ := bind_ok rest
    erw [EnvironmentRecords.context_iff] at creation
    obtain ⟨ctx,top,more⟩ := creation
    obtain ⟨start,site,allocated,installing⟩ := bind_ok more
    obtain ⟨free,rfl⟩ := (install_iff ..).mp installing
    obtain ⟨_,_,naming,ret⟩ := bind_ok rest
    obtain ⟨rfl,_⟩ := (ArrowAudit.set_name (created_get ..) rfl rfl rfl
      (lit "anonymous")).mp naming
    cases ret
    exact ⟨mid,parent,ctx,start,site,lookup,top,allocated,free,rfl⟩
  · rintro ⟨mid,parent,ctx,start,site,lookup,top,allocated,free,rfl⟩
    apply Runs.bind_normal lookup
    have new := (install_iff (caller := caller) (opts := opts) (host := host) (policy := policy)
      (o := o) (h := start) r {ctx with templateRoot := site} parent (syntaxOf source p b)).mpr
      ⟨free,rfl⟩
    refine Runs.bind_normal (EnvironmentRecords.context_iff.mpr
      ⟨ctx,top,Runs.bind_normal allocated new⟩) ?_
    exact Runs.bind_normal ((ArrowAudit.set_name (created_get ..) rfl rfl rfl
      (lit "anonymous")).mpr ⟨rfl,rfl⟩) .done

theorem bodyGoal {c : Config} {args : List Argument} {text : Source}
    (parsed : ASI.RefinedText c .AsyncFunctionBody args text b) :
    b.symbol = some .AsyncFunctionBody := by
  cases parsed with
  | parsed lex tree steps refined =>
    have same (x : Node) (marks : List Bool) : (ASI.restoreSpans marks x).symbol = x.symbol := by
      cases x <;> rfl
    rw [same,← refined.refines.symbol]
    cases tree with
    | call _ _ _ _ next => cases next; rfl

/-- End-to-end characterization of successful dynamic construction,
including the built-in frame, arbitrary host and subclass, independent
parses, actual function allocation, and caller stack restoration. -/
theorem Constructor.normal (code : Constructor r h fn) (args : List Value) (target : ObjectId) :
    let δ := ecmaDispatch caller opts host policy
    let v := args.getLast?.getD (.string JSString.empty)
    Runs δ h (construct fn args (some target)) f (.ok o) ↔
    ∃ texts body, ∃ src : DynamicSource .asynchronous texts body, ∃ mid endArgs checked p b e last,
      Converted δ r (entered r fn h) args.dropLast mid texts ∧
      Runs δ mid (dynamicString r v) endArgs (.ok body) ∧
      Runs δ endArgs (host.ensureCompile (request r args.dropLast v src)) checked (.ok ()) ∧
      DynamicAccepted (sourceFeatures r opts) src p b e ∧
      Translated r .asynchronous p b e opts ∧
      Creation δ r checked target src.full p b o last ∧ f = {last with contexts := h.contexts} := by
  intro δ v
  rw [code.construct_iff,PromiseAudit.States.active_normal]
  have same := fun (last : Heap) =>
    Success.create_iff (δ := δ) (opts := opts) (r := r) (kind := .asynchronous)
      (h := entered r fn h) (h' := last) (ctor := fn) (nt := some target)
      (xs := args.dropLast) (v := v) (fn := o)
  constructor
  · rintro ⟨last,run,reset⟩
    obtain ⟨texts,body,src,mid,endArgs,checked,p,b,e,xs,converted,hook,parsed,compiled,built⟩ :=
      (same last).mp run
    exact ⟨texts,body,src,mid,endArgs,checked,p,b,e,last,xs,converted,hook,parsed,compiled,
      creation_iff.mp built,reset⟩
  · rintro ⟨texts,body,src,mid,endArgs,checked,p,b,e,last,xs,converted,hook,parsed,compiled,
      built,reset⟩
    exact ⟨last,(same last).mpr ⟨texts,body,src,mid,endArgs,checked,p,b,e,xs,converted,hook,parsed,
      compiled,creation_iff.mpr built⟩,reset⟩

end Ecma262.Runtime.AsyncFunctionAudit
