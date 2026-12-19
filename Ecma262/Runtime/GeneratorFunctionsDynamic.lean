module

public import Ecma262.Runtime.GeneratorFunctionsDispatch
public import Ecma262.Runtime.GeneratorDefinitionAudit
public import Ecma262.Runtime.AsyncFunctionAuditDynamic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open Grammar Grammar.SourceCode FunctionDefinitionAudit DynamicAudit
open AsyncFunctionAudit (install_iff generated initialized)
open GeneratorDefinitionAudit (attach prototype_iff)
open SourceSuccess (bind_ok)
open PromiseAudit (entered)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {mode : Bool} {r caller : Realm} {h f : Heap} {o fn target : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {source : JSString} {p b : Node}

def kind (mode : Bool) : DynamicKind := if mode then .asyncGenerator else .generator

def bodyTag (mode : Bool) : NT := if mode then .AsyncGeneratorBody else .GeneratorBody

def syntaxOf (mode : Bool) (source : JSString) (p b : Node) : OrdinaryFunctionSyntax :=
  ⟨UTF16.stringToCodePoints source,p,b,hasUseStrictDirective b,mode,[],{}⟩

private theorem split_create (r : Realm) (mode : Bool) (source : JSString) (p b : Node)
    (parent : ObjectId) :
    ordinaryFunctionCreate parent (UTF16.stringToCodePoints source) p b
      (hasUseStrictDirective b) false r.globalEnv none mode = (do
      let ctx ← currentContext
      let root ← AsyncFunctionAudit.reserve p b
      AsyncFunctionAudit.install r {ctx with templateRoot := root} parent (syntaxOf mode source p b)) := by
  unfold ordinaryFunctionCreate AsyncFunctionAudit.reserve
  simp only [Bind.bind]
  apply congrArg (Program.bind _)
  funext ctx
  split <;> rfl

private theorem split_instantiate (mode : Bool) (r : Realm) (target : ObjectId) (source : JSString)
    (p b : Node) :
    instantiate (kind mode) r target source p b = (do
      let proto ← getPrototypeFromConstructor r target (fun realm => realm.generatorFunctionProto mode)
      let fn ← ordinaryFunctionCreate proto (UTF16.stringToCodePoints source) p b
        (hasUseStrictDirective b) false r.globalEnv none mode
      setFunctionName fn (.inl (key "anonymous"))
      setGeneratorPrototype r fn mode
      return fn) := by
  cases mode <;> simp only [instantiate,kind,generator,asyncMode,nameGeneratorClosure,Bind.bind,
    Bool.false_eq_true,ite_true,ite_false,Program.bind_assoc] <;> rfl

/-- The function's own internal prototype is selected from newTarget.
Its fresh prototype property always inherits from the current realm's
shared generator prototype, even when newTarget belongs to another realm. -/
def Creation (δ : Dispatch) (mode : Bool) (r : Realm) (h : Heap) (target : ObjectId)
    (source : JSString) (p b : Node) (o : ObjectId) (f : Heap) : Prop :=
  ∃ mid parent ctx start site proto,
    let active := {ctx with templateRoot := site}
    let tree := syntaxOf mode source p b
    let named := initialized r start active parent tree o
    Runs δ h (getPrototypeFromConstructor r target (fun realm => realm.generatorFunctionProto mode))
      mid (.ok parent) ∧ mid.contexts.head? = some ctx ∧ Runs δ mid (AsyncFunctionAudit.reserve p b) start (.ok site) ∧
    start.objects o = none ∧ named.objects proto = none ∧
    f = attach named o (generated r start active parent tree) r mode proto

theorem creation_iff :
    Runs (ecmaDispatch caller opts host policy) h
      (instantiate (kind mode) r target source p b) f (.ok o) ↔
    Creation (ecmaDispatch caller opts host policy) mode r h target source p b o f := by
  simp only [split_instantiate,split_create]
  have finish (start : Heap) (ctx : ExecutionContext) (parent o : ObjectId) {last out} :
      let t := syntaxOf mode source p b
      let named := initialized r start ctx parent t o
      Runs (ecmaDispatch caller opts host policy) named (setGeneratorPrototype r o mode) last out ↔
        ∃ proto, named.objects proto = none ∧
          last = attach named o (generated r start ctx parent t) r mode proto ∧ out = .ok () :=
    prototype_iff (Heap.get_set ..) rfl rfl rfl _ _
  constructor
  · intro run
    obtain ⟨mid,parent,lookup,rest⟩ := bind_ok run
    obtain ⟨_,fn,creation,rest⟩ := bind_ok rest
    erw [EnvironmentRecords.context_iff] at creation
    obtain ⟨ctx,top,more⟩ := creation
    obtain ⟨start,site,allocated,installing⟩ := bind_ok more
    obtain ⟨free,rfl⟩ := (install_iff ..).mp installing
    obtain ⟨_,_,naming,next⟩ := bind_ok rest
    obtain ⟨rfl,_⟩ := (ArrowAudit.set_name (created_get ..) rfl rfl rfl
      (lit "anonymous")).mp naming
    obtain ⟨_,_,install,done⟩ := bind_ok next
    obtain ⟨proto,vacant,rfl,_⟩ :=
      (finish start {ctx with templateRoot := site} parent fn).mp install
    cases done
    exact ⟨mid,parent,ctx,start,site,proto,lookup,top,allocated,free,vacant,rfl⟩
  · rintro ⟨mid,parent,ctx,start,site,proto,lookup,top,allocated,free,vacant,rfl⟩
    apply Runs.bind_normal lookup
    have new := (install_iff (caller := caller) (opts := opts) (host := host) (policy := policy)
      (o := o) (h := start) r {ctx with templateRoot := site} parent (syntaxOf mode source p b)).mpr
      ⟨free,rfl⟩
    refine Runs.bind_normal (EnvironmentRecords.context_iff.mpr
      ⟨ctx,top,Runs.bind_normal allocated new⟩) ?_
    refine Runs.bind_normal ((ArrowAudit.set_name (created_get ..) rfl rfl rfl
      (lit "anonymous")).mpr ⟨rfl,rfl⟩) ?_
    exact Runs.bind_normal ((finish start {ctx with templateRoot := site} parent o).mpr
      ⟨proto,vacant,rfl,rfl⟩) .done

theorem bodyGoal {c : Config} {args : List Argument} {text : Source}
    (parsed : ASI.RefinedText c (kind mode).bodyGoal args text b) :
    b.symbol = some (bodyTag mode) := by
  cases parsed with
  | parsed lex tree steps refined =>
    have same (x : Node) (marks : List Bool) : (ASI.restoreSpans marks x).symbol = x.symbol := by
      cases x <;> rfl
    rw [same,← refined.refines.symbol]
    cases tree with
    | call _ _ _ _ next => cases next; cases mode <;> rfl

/-- Both constructor flavors, including zero arguments, successful parser
and host-approval evidence, and all post-parse heap effects. -/
theorem Constructor.normal (code : Constructor mode r h fn) (args : List Value) (target : ObjectId) :
    let δ := ecmaDispatch caller opts host policy
    let v := args.getLast?.getD (.string JSString.empty)
    Runs δ h (construct fn args (some target)) f (.ok o) ↔
    ∃ texts body, ∃ src : DynamicSource (kind mode) texts body, ∃ mid endArgs checked p b e last,
      Converted δ r (entered r fn h) args.dropLast mid texts ∧
      Runs δ mid (dynamicString r v) endArgs (.ok body) ∧
      Runs δ endArgs (host.ensureCompile (request r args.dropLast v src)) checked (.ok ()) ∧
      DynamicAccepted (sourceFeatures r opts) src p b e ∧
      Translated r (kind mode) p b e opts ∧
      Creation δ mode r checked target src.full p b o last ∧ f = {last with contexts := h.contexts} := by
  intro δ v
  rw [code.construct_iff,PromiseAudit.States.active_normal]
  have defn : generatorFunctionConstructor r fn (some target) mode args opts =
      create (kind mode) r fn (some target) args.dropLast v opts := by cases mode <;> rfl
  rw [defn]
  have same := fun (last : Heap) =>
    Success.create_iff (δ := δ) (opts := opts) (r := r) (kind := kind mode)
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

end Ecma262.Runtime.GeneratorFunctions
