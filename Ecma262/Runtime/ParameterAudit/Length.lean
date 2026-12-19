module

public import Ecma262.Runtime.ParameterAudit.Metadata
public import Ecma262.Runtime.ArrayInstances.Execution
public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h final : Heap}

/-- Inspect the property installed on the allocated function, before
any call. The statement covers both lexical sites and dynamically
allocated template roots, and requires no hypothesis on a later body
translation or on the number of arguments supplied by a caller. -/
theorem created_length (arity : expectedArgumentCount params = count ps)
    (ran : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto source params body strict lexicalThis env priv async path sourceFlags)
      final (.ok fn)) :
    ∃ cell slots, final.objects fn = some cell ∧ cell.flavor = .function slots ∧
      slots.params = params ∧
      cell.base.own lengthKey = some ⟨.data (.number (Number.ofInt (count ps))) false,false,true⟩ := by
  unfold ordinaryFunctionCreate at ran
  rw [arity] at ran
  obtain ⟨ctx,_,rest⟩ := EnvironmentRecords.context_iff.mp ran
  let finish (site : TemplateSite) : Program ObjectId := do
    let mode := if lexicalThis then ThisMode.lexical else if strict then .strict else .global
    let origin := getActiveScriptOrModule (← Program.issue .contexts)
    let slots : FunctionSlots :=
      {sourceFlags,sourceText := source, params, code := body, strict,
       thisMode := mode,scope := env, privateEnv := priv, origin, asynchronous := async, site}
    let f ← alloc
      {base := Ordinary.create (some proto),realm := some ctx.realm,callable := true,
       flavor := .function slots}
    setFunctionLength f (Number.ofInt (count ps))
    return f
  have actual : ∃ mid site, Runs (ecmaDispatch initial opts host policy) mid (finish site)
      final (.ok fn) := by
    cases path with
    | some p => exact ⟨h,⟨ctx.templateRoot,p⟩,rest⟩
    | none =>
      dsimp only at rest
      split at rest
      · obtain ⟨mid,out,_,next⟩ := Conventions.steps_iff.mp rest
        cases out with
        | error => cases next
        | ok root => exact ⟨mid,⟨root,[]⟩,next⟩
      · exact ⟨h,⟨0,[]⟩,rest⟩
  obtain ⟨mid,site,after⟩ := actual
  dsimp only [finish,Bind.bind] at after
  cases after with
  | step exec more =>
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence exec
    dsimp only [Program.bind] at more
    obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp more
    obtain ⟨_,_,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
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
    exact ⟨_,_,Heap.get_set ..,rfl,rfl,rfl⟩

end Ecma262.Runtime.ParameterAudit
