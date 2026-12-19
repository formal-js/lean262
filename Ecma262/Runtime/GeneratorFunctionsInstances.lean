module

public import Ecma262.Runtime.GeneratorFunctionsDynamic

@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open Grammar Grammar.SourceCode GeneratorDefinitionAudit
open FunctionDefinitionAudit (slots)
open AsyncFunctionAudit (generated initialized)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {mode : Bool} {r caller : Realm} {h f : Heap} {o fn target parent proto : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {ctx : ExecutionContext} {text : JSString} {s : FunctionSlots} {scope : EnvId}
    {t : OrdinaryFunctionSyntax} {priv : Option PrivateEnv} {hint : FunctionName}

/-- The facts needed for a later call are independent of the mutable
prototype property and of the configurable name and length. -/
structure Ready (h : Heap) (fn : ObjectId) (owner : Realm) (s : FunctionSlots) : Prop where
  ordinary : s.classConstructor = false
  notField : s.fieldInitializerName = none
  body : s.code.symbol = some (bodyTag s.asynchronous)
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some owner ∧
    c.callable = true ∧ c.constructor = false

/-- Initial shape, distinguishing the function realm, the parent selected
by newTarget and the realm supplying the generator prototype. -/
structure Instance (h : Heap) (fn : ObjectId) (owner : Realm) (s : FunctionSlots)
    (parent : ObjectId) (text : JSString) (proto : ObjectId) (r : Realm) : Prop where
  ordinary : s.classConstructor = false
  notField : s.fieldInitializerName = none
  body : s.code.symbol = some (bodyTag s.asynchronous)
  distinct : fn ≠ proto
  fresh : h.objects proto = some (prototype r s.asynchronous)
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some owner ∧
    c.callable = true ∧ c.constructor = false ∧ c.base.prototype = some parent ∧
    c.base.own (key "prototype") = some (property proto) ∧
    c.base.own lengthKey =
      some ⟨.data (.number (.ofInt (expectedArgumentCount s.params))) false,false,true⟩ ∧
    c.base.own (key "name") = some ⟨.data (.string text) false,false,true⟩

theorem Instance.ready (proof : Instance h fn owner s parent text proto r) : Ready h fn owner s := by
  obtain ⟨_,found,kind,realm,callable,ctor,_⟩ := proof.live
  exact ⟨proof.ordinary,proof.notField,proof.body,_,found,kind,realm,callable,ctor⟩

theorem Ready.no_construct (made : Ready h fn r s) (args : List Value) (target : ObjectId) :
    ¬ Runs (ecmaDispatch caller opts host policy) h (invoke fn (.construct args target)) f out := by
  intro ran
  obtain ⟨_,live,kind,_,_,no⟩ := made.live
  obtain ⟨_,_,found,method,_⟩ := Conventions.method_iff.mp ran
  cases live.symm.trans found
  simp only [ecmaDispatch,kind,functionBody,no] at method
  contradiction

theorem literal (made : Created h ctx t scope priv hint f fn)
    (body : t.body.symbol = some (bodyTag t.asynchronous)) :
    ∃ text proto, text.val = ArrowAudit.nameUnits h hint ∧
      Instance f fn ctx.realm (slots h ctx t false scope priv)
        (ctx.realm.generatorFunctionProto t.asynchronous) text proto ctx.realm := by
  obtain ⟨p,s,c,_,_,ne,eq,blank,found,canCall,canMake,realm,flavor,parent,length,name,initial,_⟩ :=
    made.shape
  exact ⟨s,p,eq,rfl,rfl,body,ne.symm,blank,c,found,flavor,realm,canCall,canMake,parent,
    initial,length,name⟩

theorem expression {binding : Option JSString}
    (made : Produced h ctx t scope binding f fn) (body : t.body.symbol = some (bodyTag t.asynchronous)) :
    ∃ s text proto, s.asynchronous = t.asynchronous ∧ s.code = t.body ∧
      Instance f fn ctx.realm s (ctx.realm.generatorFunctionProto t.asynchronous) text proto ctx.realm := by
  cases binding with
  | none =>
    obtain ⟨_,_,_,info⟩ := literal made body
    exact ⟨_,_,_,rfl,rfl,info⟩
  | some id =>
    obtain ⟨env,built,_,fresh,rfl⟩ := made
    obtain ⟨_,_,_,info⟩ := literal fresh body
    exact ⟨_,_,_,rfl,rfl,info.ordinary,info.notField,info.body,info.distinct,info.fresh,info.live⟩

theorem Constructor.created (code : Constructor mode r h fn) (args : List Value)
    (ran : Runs (ecmaDispatch caller opts host policy) h (construct fn args (some target)) f (.ok o)) :
    ∃ owner s parent proto,
      Instance f o owner s parent (lit "anonymous") proto r ∧
      s.asynchronous = mode ∧ s.scope = r.globalEnv ∧ s.privateEnv = none ∧
      ∃ texts body, ∃ src : DynamicSource (kind mode) texts body, ∃ e,
        DynamicAccepted (sourceFeatures r opts) src s.params s.code e ∧
        s.sourceText = UTF16.stringToCodePoints src.full ∧ s.strict = hasUseStrictDirective s.code := by
  obtain ⟨texts,body,src,_,_,_,p,b,e,_,_,_,_,parsed,_,built,rfl⟩ :=
    (code.normal args target).mp ran
  obtain ⟨_,parent,frame,start,site,proto,_,_,_,_,free,rfl⟩ := built
  let active := {frame with templateRoot := site}
  let tree := syntaxOf mode src.full p b
  have present : (initialized r start active parent tree o).objects o =
      some (generated r start active parent tree) := Heap.get_set ..
  obtain ⟨diff,installed,blank,own⟩ := attach_shape present free r mode
  exact ⟨frame.realm,slots start active tree false r.globalEnv none,parent,proto,
    ⟨rfl,rfl,bodyGoal parsed.bodyParse,diff,blank,_,installed,rfl,rfl,rfl,rfl,rfl,own,rfl,rfl⟩,
    rfl,rfl,rfl,texts,body,src,e,parsed,rfl,rfl⟩

theorem compile {params : List Parameter} {program body : ScriptBody}
    (yes : Ready h fn r s)
    (header : ScriptSyntax.translateBody r (s.config r) opts s.params (0::s.site.path) =
      .ok (.params params))
    (code : ScriptSyntax.translateBody r (s.config r) opts s.code (1::s.site.path) =
      .ok (.body program))
    (legacy : ScriptSyntax.withLegacySites (s.config r) opts s.code (1::s.site.path) program = .ok body) :
    compileFunction r s opts = .ok ⟨params,body.denote r⟩ := by
  have goals : s.code.symbol.any
      (if s.asynchronous then [NT.AsyncFunctionBody,.AsyncConciseBody,.AsyncGeneratorBody]
       else [.FunctionBody,.ConciseBody,.GeneratorBody,.ClassStaticBlockBody]).contains = true := by
    rw [yes.body]
    cases s.asynchronous <;> rfl
  unfold compileFunction compileFunctionData
  dsimp only
  simp only [header,yes.notField,goals,code,Bind.bind,Except.bind,ite_true,legacy]
  rfl

end Ecma262.Runtime.GeneratorFunctions
