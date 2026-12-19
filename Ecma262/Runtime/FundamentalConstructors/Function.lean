module

public import Ecma262.Runtime.FundamentalConstructors.Primitive
public import Ecma262.Runtime.FunctionDefinitionAudit.Declaration
public import Ecma262.Runtime.TemplateAudit.Sites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors
open Grammar Grammar.SourceCode FunctionDefinitionAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h mid final : Heap} {k : Kind} {fn parent : ObjectId}
  {params body : Node} {source : JSString}

theorem function_direct (r : Realm) (args : List Value) (opts : ScriptSyntax.Options) :
    onCall .function r args opts =
      objectResult (onNew .function r args r.functionConstructor opts) := by
  change objectResult (DynamicAudit.create .normal r r.functionConstructor none args.dropLast
      (args.getLast?.getD (.string JSString.empty)) opts) =
    objectResult (DynamicAudit.create .normal r r.functionConstructor (some r.functionConstructor)
      args.dropLast (args.getLast?.getD (.string JSString.empty)) opts)
  rw [DynamicAudit.constructor_steps (opts := opts),DynamicAudit.constructor_steps (opts := opts)]
  rfl

def syntaxTree (source : JSString) (params body : Node) : OrdinaryFunctionSyntax :=
  ⟨UTF16.stringToCodePoints source,params,body,hasUseStrictDirective body,false,[],{}⟩

/-- The closure is built after the prototype lookup. A syntactic
template in the body or a parameter default can cause an intervening
root allocation, which has no effect on object freshness. -/
private theorem created_dynamic (r : Realm)
    (run : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate parent (UTF16.stringToCodePoints source) params body
        (hasUseStrictDirective body) false r.globalEnv none false) final (.ok fn)) :
    ∃ ready ctx, ready.objects = h.objects ∧ h.objects fn = none ∧
      final = created ready ctx (syntaxTree source params body) parent false r.globalEnv none fn := by
  unfold ordinaryFunctionCreate at run
  obtain ⟨creator,top,rest⟩ := EnvironmentRecords.context_iff.mp run
  dsimp only at rest
  split at rest
  case' isTrue =>
    obtain ⟨_,_,alloc,tail⟩ := SourceSuccess.bind_ok rest
    obtain ⟨rfl,eq⟩ := (TemplateAudit.dynamic _ _ _ _).mp alloc
    cases eq
    clear rest
    have rest := tail
    clear tail
  all_goals
    dsimp only [pure,Program.done,Bind.bind,Program.bind] at rest
    cases rest with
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
      first
      | refine ⟨_,{creator with templateRoot := 0},?_,free,rfl⟩; rfl
      | exact ⟨{h with dynamicRootCount := h.dynamicRootCount+1},{creator with templateRoot := 2*h.dynamicRootCount+1},rfl,free,rfl⟩

/-- Features of a freshly constructed Function independent of the
chosen object identities or the value of NewTarget.prototype. -/
structure Initialized (r : Realm) (before final : Heap) (fn parent : ObjectId)
    (source : JSString) (params body : Node) : Prop where
  fresh : before.objects fn = none
  instanceData : ∃ c slots p, final.objects fn = some c ∧
    c.flavor = .function slots ∧ c.callable = true ∧ c.constructor = true ∧
    c.constructorKind = .base ∧ c.base.prototype = some parent ∧
    slots.sourceText = UTF16.stringToCodePoints source ∧ slots.params = params ∧
    slots.code = body ∧ slots.strict = hasUseStrictDirective body ∧
    slots.scope = r.globalEnv ∧ slots.privateEnv = none ∧ slots.asynchronous = false ∧
    c.base.own (key "name") = some (StandardObjects.metadata (.string (lit "anonymous"))) ∧
    c.base.own lengthKey =
      some (StandardObjects.metadata (.number (Number.ofInt (expectedArgumentCount params)))) ∧
    before.objects p = none ∧ fn ≠ p ∧ final.objects p = some (prototype r fn) ∧
    c.base.own (key "prototype") = some ⟨.data (.object p) true,false,false⟩ ∧
    (prototype r fn).base.own (key "constructor") = some ⟨.data (.object fn) true,false,true⟩

theorem instantiate (run : Runs (ecmaDispatch initial opts host policy) h
    (DynamicAudit.instantiate .normal r target source params body) final (.ok fn)) :
    ∃ before parent, Runs (ecmaDispatch initial opts host policy) h
      (getPrototypeFromConstructor r target Realm.functionProto) before (.ok parent) ∧
      Initialized r before final fn parent source params body := by
  unfold DynamicAudit.instantiate at run
  obtain ⟨before,parent,lookup,more⟩ := SourceSuccess.bind_ok run
  obtain ⟨_,id,made,more⟩ := SourceSuccess.bind_ok more
  obtain ⟨ready,ctx,objects,free,rfl⟩ := created_dynamic r made
  let tree := syntaxTree source params body
  let base := functionCell ready ctx tree parent false r.globalEnv none
  let createdHeap := created ready ctx tree parent false r.globalEnv none id
  have live : createdHeap.objects id = some base := created_get ..
  obtain ⟨_,_,name,more⟩ := SourceSuccess.bind_ok more
  obtain ⟨s,units,rfl,_⟩ := (ArrowAudit.set_name_iff live rfl rfl rfl _).mp name
  have nameEq : s = lit "anonymous" := Subtype.ext units
  subst s
  obtain ⟨_,_,make,done⟩ := SourceSuccess.bind_ok more
  cases done
  let named := ArrowAudit.named base (lit "anonymous")
  have saved : (createdHeap.set fn named).objects fn = some named := Heap.get_set ..
  obtain ⟨p,unused,ne,rfl,_⟩ := (FunctionDefinitionAudit.constructor_iff saved rfl rfl rfl r).mp make
  obtain ⟨found,back,front,link⟩ := constructor_pair (h := createdHeap.set fn named) (r := r)
    (cell := named) ne
  have fresh : before.objects p = none := by
    unfold createdHeap created at unused
    rwa [Heap.get_other _ _ _ _ ne.symm,Heap.get_other _ _ _ _ ne.symm,
      Heap.get_other _ _ _ _ ne.symm,objects] at unused
  exact ⟨_,parent,lookup,free,_,_,p,found,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,fresh,ne,back,front,link⟩

/-- Recover the selected prototype, checked parameter/body trees and
initialized closure for direct or derived construction. The target's
prototype lookup occurs after all conversions and host authorization. -/
theorem function_result {args : List Value} {target : ObjectId}
    (run : Runs (ecmaDispatch initial opts host policy) h
      (onNew .function r args target opts) final (.ok fn)) :
    ∃ texts bodyText, ∃ src : DynamicSource .normal texts bodyText,
      ∃ approved p b expr before parent,
        DynamicAccepted (sourceFeatures r opts) src p b expr ∧
        DynamicAudit.Translated r .normal p b expr opts ∧
        Runs (ecmaDispatch initial opts host policy) approved
          (getPrototypeFromConstructor r target Realm.functionProto) before (.ok parent) ∧
        Initialized r before final fn parent src.full p b := by
  change Runs _ _ (DynamicAudit.create .normal r r.functionConstructor (some target)
    args.dropLast (args.getLast?.getD (.string JSString.empty)) opts) _ _ at run
  obtain ⟨texts,bodyText,src,_,_,_,p,b,e,_,_,_,syntaxOk,translated,made⟩ :=
    DynamicAudit.Success.create_iff.mp run
  obtain ⟨before,parent,lookup,built⟩ := instantiate made
  exact ⟨texts,bodyText,src,_,p,b,e,before,parent,syntaxOk,translated,lookup,built⟩

end Ecma262.Runtime.FundamentalConstructors
