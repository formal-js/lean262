import Ecma262.Runtime.GeneratorFunctions
import Checks.GeneratorDefinitionAudit

namespace Checks.GeneratorFunctions
open Ecma262 Ecma262.Runtime Ecma262.Runtime.GeneratorFunctions
open Ecma262.Runtime.GeneratorDefinitionAudit
open FunctionDefinitionAudit (slots)
open Checks.GeneratorSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def tree (mode : Bool) := if mode then asyncTree else syncTree

variable {h : Heap} {ctx : ExecutionContext} {outer : EnvId} {rest : ContextStack}
    {fn proto g : ObjectId}

def parsed (h : Heap) (ctx : ExecutionContext) (outer : EnvId) (mode : Bool) :=
  slots h ctx (spec (tree mode) mode []) false outer ctx.privateEnv

theorem recompile (h : Heap) (ctx : ExecutionContext) (outer : EnvId) (mode : Bool) :
    compileFunction ctx.realm (parsed h ctx outer mode) {} =
      .ok ⟨[],expectedBody.denote ctx.realm⟩ := by
  cases mode <;> rfl

/-- The actual two parsed expressions with body “yield false;”. From the
compiler result and expression evaluation, identify the callable closure,
show what a normal call means, and check the concrete initial suspension
at the boundary after declaration instantiation. -/
theorem both (mode : Bool)
    (top : h.contexts = ctx :: rest) (lexical : ctx.lexical = some outer)
    (free : h.objects fn = none) (vacant : h.objects proto = none) (diff : proto ≠ fn)
    (unused : h.objects g = none) (newFn : g ≠ fn) (newP : g ≠ proto)
    (fresh : h.generators g = none) :
    let r := ctx.realm
    let δ := ecmaDispatch r
    let t := spec (tree mode) mode []
    let s := parsed h ctx outer mode
    let after := completedHeap h ctx t outer ctx.privateEnv fn proto JSString.empty
    let code : FunctionCode := ⟨[],expectedBody.denote r⟩
    let action := task r s code
    (∃ expr, ScriptSyntax.translateBody r {} {} (tree mode) [] = .ok (.expr expr) ∧
      Runs δ h (expr.eval r) after (.ok (.value (.object fn)))) ∧
    Instance after fn r s (r.generatorFunctionProto mode) JSString.empty proto r ∧
    (∀ recv args final value,
      Runs δ after (call (.object fn) recv args) final (.ok value) ↔
        Call δ after fn r s code recv args final value) ∧
    (∃ final, Runs δ after (evaluateGeneratorBody r fn mode (.done ()) action)
      final (.ok (.object g)) ∧ Suspended final g mode proto action) := by
  intro r δ t s after code action
  have head : h.contexts.head? = some ctx := by rw [top]; rfl
  have made : Created h ctx t outer ctx.privateEnv (.inl (.str JSString.empty)) after fn :=
    ⟨proto,JSString.empty,free,vacant,diff,rfl,rfl⟩
  have tag : t.body.symbol = some (bodyTag t.asynchronous) := by
    unfold t
    cases mode <;> rfl
  obtain ⟨text,p,units,shape⟩ := literal made tag
  have name : text = JSString.empty := Subtype.ext units
  subst text
  have live : after.objects fn = some _ := (Heap.get_set ..)
  have found : p = proto := by
    obtain ⟨_,live',_,_,_,_,_,own,_⟩ := shape.live
    cases live'.symm.trans live
    change some (property proto) = some (property p) at own
    cases own
    rfl
  subst p
  refine ⟨(Checks.GeneratorDefinitionAudit.expression_runs mode [] head lexical).mpr
    ⟨fn,made,rfl⟩, shape, fun recv args _ _ => shape.ready.normal (recompile ..) recv args,?_⟩
  have available : after.objects g = none := by
    simp [after,completedHeap,attach,createdWithName,FunctionDefinitionAudit.created,Heap.set,
      newFn,newP,unused]
  let last := parked (staged after mode g proto) g ctx rest action
  have init : Started after mode proto g action last := ⟨ctx,rest,top,available,fresh,rfl⟩
  exact ⟨last,evaluate_iff.mpr (.inr ⟨after,.done,.inr
    ⟨after,proto,g,(shape.select _ _).mpr ⟨rfl,rfl⟩,init,rfl⟩⟩),init.suspended⟩

end Checks.GeneratorFunctions
