module

public import Ecma262.Runtime.GeneratorFunctionsExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open GeneratorDefinitionAudit
open FunctionDefinitionAudit (slots created_get create_iff)
open SourceSuccess (bind_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {fn : ObjectId} {t : OrdinaryFunctionSyntax}

private theorem assigned {home : ObjectId} {c : Cell} {δ : Dispatch}
    (found : h.objects fn = some c)
    (ran : Runs δ h (makeMethod fn home) f (.ok ())) :
    f = h.set fn {c with homeObject := some home} := by
  cases ran with
  | step read rest =>
    obtain ⟨_,live,rfl,rfl⟩ := EnvironmentRecords.evidence read
    cases found.symm.trans live
    change ReferenceRecords.run δ (write fn {c with homeObject := some home}) _ _ _ at rest
    rw [ReferenceRecords.run_write] at rest
    exact rest.2.1

/-- Generator methods, including private and computed names. All creation
properties apply at publication time. A later observable definition on
an exotic home object may itself mutate the function or call it. -/
theorem method_instance {home : ObjectId} {keyTerm : MethodName}
    {enumerable : Bool} {value : MethodResult}
    (body : t.body.symbol = some (bodyTag t.asynchronous))
    (ran : Runs (ecmaDispatch caller opts host policy) h
      (generatorMethodDefinitionEvaluation t keyTerm home enumerable) f (.ok value)) :
    let δ := ecmaDispatch caller opts host policy
    ∃ mid property ctx env fn text proto before,
      Runs δ h keyTerm.evaluate mid (.ok property) ∧ mid.contexts.head? = some ctx ∧
      ctx.lexical = some env ∧ mid.objects fn = none ∧ text.val = ArrowAudit.nameUnits mid property ∧
      Instance before fn ctx.realm (slots mid ctx t false env ctx.privateEnv)
        (ctx.realm.generatorFunctionProto t.asynchronous) text proto ctx.realm ∧
      (before.objects fn).bind Cell.homeObject = some home ∧
      Runs δ before (defineMethodProperty home property fn enumerable) f (.ok value) := by
  intro δ
  unfold generatorMethodDefinitionEvaluation at ran
  obtain ⟨mid,property,keyRun,rest⟩ := bind_ok ran
  erw [EnvironmentRecords.context_iff] at rest
  obtain ⟨ctx,top,next⟩ := rest
  obtain ⟨env,scope,next⟩ := EnvironmentRecords.required_iff.mp next
  obtain ⟨_,fn,alloc,tail⟩ := bind_ok next
  obtain ⟨_,free,rfl,eq⟩ := (create_iff top t
    (ctx.realm.generatorFunctionProto t.asynchronous) false env ctx.privateEnv).mp alloc
  cases eq
  obtain ⟨_,u,methodRun,rest⟩ := bind_ok tail
  cases u
  obtain rfl := assigned (created_get ..) methodRun
  obtain ⟨before,_,close,finish⟩ := bind_ok rest
  obtain ⟨_,_,naming,link⟩ := bind_ok close
  obtain ⟨text,units,rfl,_⟩ := (ArrowAudit.set_name_iff (Heap.get_set ..) rfl rfl rfl property).mp naming
  obtain ⟨proto,vacant,rfl,_⟩ :=
    (prototype_iff (Heap.get_set ..) rfl rfl rfl ctx.realm t.asynchronous).mp link
  obtain ⟨distinct,installed,blank,own⟩ := attach_shape (Heap.get_set ..) vacant ctx.realm t.asynchronous
  refine ⟨mid,property,ctx,env,fn,text,proto,_,keyRun,top,scope,free,units,
    ⟨rfl,rfl,body,distinct,blank,_,installed,rfl,rfl,rfl,rfl,rfl,own,rfl,rfl⟩,?_,finish⟩
  rw [installed]
  rfl

end Ecma262.Runtime.GeneratorFunctions
