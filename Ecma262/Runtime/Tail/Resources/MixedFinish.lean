module

public import Ecma262.Runtime.Tail.Resources.Mixed

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {id : EnvId} {ctx : ExecutionContext}
  {recv : Value} {t : OrdinaryFunctionSyntax} {out : Outcome Completion}
local notation "machine" => ecmaDispatch initial opts host policy

theorem CallSite.returned (site : CallSite h ctx id recv) (p : ReturnsThis opts t)
    (run : Runs machine h (body r t).run f out) :
    Transfer p h ctx id f ∧ out = .ok (.returnValue recv) := by
  change Runs _ _ (sequence [returnStatement r (some (expression r t))]) _ _ at run
  rw [StatementAudit.one] at run
  obtain ⟨mid,res,expr,last⟩ := Conventions.steps_iff.mp run
  obtain ⟨move,rfl⟩ := (site.values p).mp expr
  cases last
  exact ⟨move,rfl⟩

theorem CallSite.completed_run (site : CallSite h ctx id recv) (p : ReturnsThis opts t)
    (run : Runs machine h (completed r (body r t).run) f out) :
    Transfer p h ctx id f ∧ out = .ok (.returnValue recv) := by
  obtain ⟨mid,res,stmt,last⟩ := ZipAudit.inspect_iff.mp run
  obtain ⟨move,rfl⟩ := site.returned p stmt
  cases last
  exact ⟨move,rfl⟩

theorem CallSite.finished_iff (site : CallSite h ctx id recv) (p : ReturnsThis opts t) :
    Runs machine h (evaluateFunctionStatementList r (body r t)) f out ↔
      Transfer p h ctx id f ∧ out = .ok (.returnValue recv) := by
  constructor
  · simp only [evaluateFunctionStatementList,Bind.bind,EnvironmentRecords.context_iff]
    rintro ⟨c,top,run⟩
    rw [site.top] at top
    cases top
    obtain ⟨i,present,next⟩ := EnvironmentRecords.required_iff.mp run
    rw [site.lex] at present
    cases present
    obtain ⟨mid,res,stmt,rest⟩ := Conventions.steps_iff.mp next
    obtain ⟨move,rfl⟩ := site.completed_run p stmt
    obtain ⟨e,env,_,empty⟩ := site.outer
    have read : Exact machine mid (resourcesOf id) mid [] := by
      intro m ans
      simp only [resourcesOf,Bind.bind,EnvironmentRecords.read_at (move.retains env),
        EnvironmentRecords.required_iff]
      constructor
      · rintro ⟨⟨d,write⟩,eq,done⟩
        cases eq;cases done;exact ⟨rfl,congrArg Except.ok empty⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,rfl,by rw [← empty]; exact .done⟩
    have done := (ProxyAudit.exact_bind (k := fun stack =>
      disposeResources r stack (.returnValue recv)) read).mp rest
    cases done
    exact ⟨move,rfl⟩
  · rintro ⟨move,rfl⟩
    exact site.finished p move

end Ecma262.Runtime.Tail.Resources.Mixed
