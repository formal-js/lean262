module

public import Ecma262.Runtime.AsyncFunctionAuditDynamic
public import Ecma262.Runtime.ArrowAudit.Call
public import Ecma262.Runtime.MethodDefinitionAudit.Execution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncFunctionAudit
open Grammar Grammar.SourceCode FunctionDefinitionAudit
open SourceSuccess (bind_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r caller : Realm} {h f after : Heap} {o fn target : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx : ExecutionContext} {source : JSString} {p b : Node}
    {t : OrdinaryFunctionSyntax} {env : EnvId} {priv : Option PrivateEnv}
    {name : Key ⊕ PrivateName} {s : FunctionSlots} {parent : ObjectId} {text : JSString}

/-- Initial instance properties. The callee code, independently of the
current name or length descriptor, determines subsequent calls. -/
structure Instance (h : Heap) (fn : ObjectId) (r : Realm) (s : FunctionSlots)
    (parent : ObjectId) (text : JSString) : Prop where
  async : s.asynchronous = true
  ordinary : s.classConstructor = false
  notField : s.fieldInitializerName = none
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some r ∧
    c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some parent ∧
    c.base.own (key "prototype") = none ∧
    c.base.own lengthKey =
      some ⟨.data (.number (.ofInt (expectedArgumentCount s.params))) false,false,true⟩ ∧
    c.base.own (key "name") = some ⟨.data (.string text) false,false,true⟩

theorem Instance.no_construct (made : Instance h fn r s parent text)
    (args : List Value) (target : ObjectId) :
    ¬ Runs (ecmaDispatch caller opts host policy) h (invoke fn (.construct args target)) f out := by
  intro ran
  obtain ⟨_,live,kind,_,_,no,_⟩ := made.live
  obtain ⟨_,_,found,method,_⟩ := Conventions.method_iff.mp ran
  cases live.symm.trans found
  simp only [ecmaDispatch,kind,functionBody,no] at method
  contradiction

theorem declaration (built : Built h ctx t name env priv fn f) (yes : t.asynchronous = true) :
    ∃ text, text.val = ArrowAudit.nameUnits h name ∧
      Instance f fn ctx.realm (slots h ctx t false env priv) ctx.realm.asyncFunctionProto text := by
  obtain ⟨text,c,units,info⟩ := built.observe
  refine ⟨text,units,yes,rfl,rfl,c,info.found,info.captured,info.realm,info.callable,?_,?_,
    info.async yes,info.length,info.functionName⟩
  · simp [info.constructorFlag,yes]
  · simp [info.inherits,proto,yes]

theorem arrow {name : Option (Key ⊕ PrivateName)}
    (built : ArrowAudit.Instantiated h t name f fn) (yes : t.asynchronous = true) :
    ∃ ctx env text, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      text.val = ArrowAudit.nameUnits h (name.getD (.inl (.str JSString.empty))) ∧
      Instance f fn ctx.realm (ArrowAudit.closure h ctx env t) ctx.realm.asyncFunctionProto text := by
  obtain ⟨ctx,env,text,top,scope,units,found,kind,proto,_,len,n,no,_,callable,ctor⟩ := built.properties
  exact ⟨ctx,env,text,top,scope,units,yes,rfl,rfl,_,found,kind,rfl,callable,ctor,
    by simpa [ArrowAudit.prototype,yes] using proto,no,len,n⟩

theorem dynamic (built : Creation δ r h target source p b o f) :
    ∃ mid parent ctx start site,
      Runs δ h (getPrototypeFromConstructor r target Realm.asyncFunctionProto) mid (.ok parent) ∧
      mid.contexts.head? = some ctx ∧ Runs δ mid (reserve p b) start (.ok site) ∧
      start.objects o = none ∧
      Instance f o ctx.realm
        (slots start {ctx with templateRoot := site} (syntaxOf source p b) false r.globalEnv none)
        parent (lit "anonymous") := by
  obtain ⟨mid,parent,ctx,start,site,lookup,top,chosen,free,rfl⟩ := built
  exact ⟨mid,parent,ctx,start,site,lookup,top,chosen,free,rfl,rfl,rfl,_,Heap.get_set ..,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Constructor.created (code : Constructor r h fn) (args : List Value)
    (ran : Runs (ecmaDispatch caller opts host policy) h (construct fn args (some target)) f (.ok o)) :
    ∃ owner s parent,
      Instance f o owner s parent (lit "anonymous") ∧
      s.scope = r.globalEnv ∧ s.privateEnv = none ∧ s.code.symbol = some .AsyncFunctionBody ∧
      ∃ texts body, ∃ src : DynamicSource .asynchronous texts body, ∃ e,
        DynamicAccepted (sourceFeatures r opts) src s.params s.code e ∧
        s.sourceText = UTF16.stringToCodePoints src.full ∧ s.strict = hasUseStrictDirective s.code := by
  obtain ⟨texts,body,src,_,_,_,p,b,e,_,_,_,_,parsed,_,built,rfl⟩ :=
    (code.normal args target).mp ran
  obtain ⟨_,parent,ctx,start,site,_,_,_,_,made⟩ := dynamic built
  refine ⟨ctx.realm,slots start {ctx with templateRoot := site} (syntaxOf src.full p b) false
    r.globalEnv none,parent,?_,rfl,rfl,bodyGoal parsed.bodyParse,texts,body,src,e,parsed,rfl,rfl⟩
  exact ⟨made.async,made.ordinary,made.notField,made.live⟩

private theorem home {home : ObjectId} {c : Cell} {δ : Dispatch}
    (found : h.objects fn = some c) :
    Runs δ h (makeMethod fn home) f (.ok ()) ↔ f = h.set fn {c with homeObject := some home} := by
  constructor
  · intro ran
    cases ran with
    | step read rest =>
      obtain ⟨_,live,rfl,rfl⟩ := EnvironmentRecords.evidence read
      cases found.symm.trans live
      change ReferenceRecords.run δ (write fn {c with homeObject := some home}) _ _ _ at rest
      rw [ReferenceRecords.run_write] at rest
      exact rest.2.1
  · rintro rfl
    exact .step (.read found) (.step (.write found) .done)

/-- Before publication on an arbitrary home object, including private
class methods and computed keys. Publication itself may invoke user code. -/
theorem method {homeObj : ObjectId} {keyTerm : MethodName} {enumerable : Bool} {value : MethodResult}
    (ran : Runs (ecmaDispatch caller opts host policy) h
      (methodDefinitionEvaluation t keyTerm .asynchronous homeObj enumerable) f (.ok value)) :
    let δ := ecmaDispatch caller opts host policy
    ∃ mid property ctx env fn text before,
      Runs δ h keyTerm.evaluate mid (.ok property) ∧ mid.contexts.head? = some ctx ∧
      ctx.lexical = some env ∧ mid.objects fn = none ∧ text.val = ArrowAudit.nameUnits mid property ∧
      Instance before fn ctx.realm (slots mid ctx {t with asynchronous := true} false env ctx.privateEnv)
        ctx.realm.asyncFunctionProto text ∧
      (before.objects fn).bind Cell.homeObject = some homeObj ∧
      Runs δ before (defineMethodProperty homeObj property fn enumerable) f (.ok value) := by
  intro δ
  unfold methodDefinitionEvaluation at ran
  obtain ⟨_,method,prepared,publish⟩ := bind_ok ran
  unfold createMethodClosure at prepared
  obtain ⟨mid,property,keyRun,rest⟩ := bind_ok prepared
  erw [EnvironmentRecords.context_iff] at rest
  obtain ⟨ctx,top,next⟩ := rest
  obtain ⟨env,scope,next⟩ := EnvironmentRecords.required_iff.mp next
  obtain ⟨_,fn,alloc,tail⟩ := bind_ok next
  obtain ⟨_,free,rfl,eq⟩ := (create_iff top {t with asynchronous := true}
    ctx.realm.asyncFunctionProto false env ctx.privateEnv).mp alloc
  cases eq
  obtain ⟨_,u,methodRun,done⟩ := bind_ok tail
  cases u
  obtain rfl := (home (created_get ..)).mp methodRun
  cases done
  obtain ⟨before,_,naming,finish⟩ := bind_ok publish
  obtain ⟨text,units,rfl,_⟩ := (ArrowAudit.set_name_iff (Heap.get_set ..) rfl rfl rfl property).mp naming
  refine ⟨mid,property,ctx,env,fn,text,_,keyRun,top,scope,free,units,
    ⟨rfl,rfl,rfl,_,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,finish⟩
  rw [Heap.get_set]
  rfl

end Ecma262.Runtime.AsyncFunctionAudit
