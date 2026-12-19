module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchPath
public import Ecma262.Runtime.StatementAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (count Compiled reference invokeAt target)
open Lexical (Room atStack)
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {h f : Heap} {r : Realm} {s : FunctionSlots} {fn : ObjectId}
  {m n k i : Nat} {t : OrdinaryFunctionSyntax} {δ : Dispatch}
  {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch r {} host policy

/-- The compact alternative specializes only the script's last call.
Both binding and argument expressions, receiver selection and the two
callability checks run before the selected function starts looping.
Its validity is proved only for the closure and global input below. -/
def compactCall (r : Realm) (s : FunctionSlots) : Evaluation := do
  let (value,ref) ← readOperand r (← Branch.readF)
  let recv ← callReceiver ref
  let supplied ← inputArgs r
  unless ← isCallable value do return ← .raise .typeError
  let selected ← Effects.Request.select ⟨value,recv,supplied⟩
  let saved ← Program.issue .contexts
  let answer ← (Program.repeatFrom selected (Branch.enter r s)).capture
  Program.issue (.replaceContexts saved)
  return .value (← Program.endWith answer)

/-- The script with its final call replaced by `op`. -/
def withCall (r : Realm) (t : OrdinaryFunctionSyntax) (op : Evaluation) : BodyCode :=
  {(program t).denote r with
    run := sequence [directive.run r,(declaration t).run r,expressionStatement r op]}

theorem program_denote (r : Realm) (t : OrdinaryFunctionSyntax) :
    (program t).denote r = withCall r t (outerCall r) := by
  unfold withCall ScriptBody.denote
  congr 1

theorem Path.start (p : Path δ r s fn i m h k n f) : Global h r s fn i m := by
  cases p <;> assumption

theorem Path.calls (p : Path machine r s fn i n h k n f)
    (code : Compiled {} r s) (top : h.contexts.head? = some (scriptContext r i)) :
    Runs machine h (outerCall r) (atStack f h.contexts) (.ok (.value (count 0))) ∧
    Runs machine h (compactCall r s) (atStack f h.contexts) (.ok (.value (count 0))) := by
  have site := p.start.outer (δ := machine) top
  refine ⟨site.invoke p.start false site.actual (p.replay code h.contexts),?_⟩
  have select : Runs machine h (Effects.Request.select ⟨.object fn,.undefined,[count n]⟩)
      h (.ok (target fn n)) := by
    obtain ⟨c,live,_,_,yes⟩ := p.start.live
    simp only [Effects.Request.select,Bind.bind,CollectionKeys.Methods.read_at live,yes,ite_true]
    exact .done
  refine site.name.bind_normal (site.value.bind_normal (site.receiver.bind_normal
    (site.actual.bind_normal (site.callable.bind_normal (select.bind_normal ?_)))))
  have finish := p.loop.bind_normal (k := fun v => Program.done (Operand.value v)) .done
  simp only [Branch.execute,Bind.bind,Program.bind_assoc] at finish
  exact finish

def result : Completion := .normal (some (count 0))

theorem statements {op : Evaluation}
    (declare : Runs δ (reserved h r i m) ((declaration t).run r)
      (closed h r i m t fn) (.ok (.normal none)))
    (call : Runs δ (closed h r i m t fn) op f (.ok (.value (count 0)))) :
    Runs δ (reserved h r i m) (withCall r t op).run f (.ok result) := by
  have eval : Runs δ (closed h r i m t fn) (evalValue r op) f (.ok (count 0)) :=
    call.bind_normal .done
  have last : Runs δ (closed h r i m t fn) (expressionStatement r op) f (.ok result) :=
    eval.bind_normal .done
  have first : Runs δ (reserved h r i m) (directive.run r) (reserved h r i m)
      (.ok (.normal (some (.string (lit "use strict"))))) := .done
  refine StatementAudit.normal_iff.mpr ?_
  exact .cons first (.cons declare (.cons last .nil))

theorem evaluate {op : Evaluation}
    (init : Runs δ (entered h r i)
      (globalDeclarationInstantiation r.globalEnv (program t).lexical
        ((program t).variables.map IR.VarDecl.denote) (program t).legacySites) (reserved h r i m) (.ok ()))
    (work : Runs δ (reserved h r i m) (withCall r t op).run f (.ok result)) :
    Runs δ h (scriptEvaluation r i (withCall r t op)) (atStack f h.contexts) (.ok result) := by
  refine GlobalAudit.restored.mpr ⟨f,?_,rfl⟩
  apply Runs.bind_normal
  · exact (init.bind_normal (k := fun _ => Program.bind (withCall r t op).run (fun c =>
      match c with
      | .normal none => Program.done (.normal (some .undefined))
      | other => Program.done other)) (work.bind_normal .done)).capture
  · exact .done

theorem evaluate_both (openName : OpenName r h)
    (blank : h.envs r.globalEnv = some (.global (givenX r n))) (fresh : h.objects fn = none)
    (p : Path machine r (slots h r i n t) fn i n (closed h r i n t fn) k n f)
    (code : Compiled {} r (slots h r i n t)) :
    Runs machine h (scriptEvaluation r i ((program t).denote r)) (atStack f h.contexts) (.ok result) ∧
    Runs machine h (scriptEvaluation r i (withCall r t (compactCall r (slots h r i n t))))
      (atStack f h.contexts) (.ok result) := by
  have binding := instantiate (host := host) (policy := policy) blank openName t i
  have declare := close (r := r) (host := host) (policy := policy) fresh i n t
  obtain ⟨one,two⟩ := p.calls code rfl
  exact ⟨evaluate (f := atStack f (closed h r i n t fn).contexts) binding (statements declare one),
    evaluate (f := atStack f (closed h r i n t fn).contexts) binding (statements declare two)⟩

end Ecma262.Runtime.Tail.Resources.ScriptBranch
