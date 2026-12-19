module

public import Ecma262.Runtime.CallableAuditEffects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {slots : FunctionSlots} {args : List Value} {id : EnvId} {it holder : ObjectId}
  {outer : FunctionEnv} {name : JSString}

def member (home : Realm) (name : JSString) : Evaluation := do
  let lhs : Evaluation := do return .value (← resolveThisBinding)
  let ref ← (do return evaluatePropertyAccessWithIdentifierKey (← evalValue home lhs) name true)
  return .ref ref

/-- The compiled concise body for an ordinary strict lexical arrow
whose expression deletes a named property of its captured this value. -/
def deletion (home : Realm) (name : JSString) : Statement :=
  returnStatement home (some (do return .value (← unary home .delete (member home name))))

/-- The freshly allocated arrow frame has lexical this. Resolution
passes through it into the enclosing function, irrespective of the
receiver passed when this arrow is used as an accessor. -/
theorem lexical_this (shape : Concise slots) (fresh : h.envs id = none)
    (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) :
    let start := afterSetup h home fn slots args id it
    Exact δ start resolveThisBinding start (.object holder) := by
  intro start
  have different : slots.scope ≠ id := by rintro eq;rw [eq,fresh] at outside;contradiction
  have here : start.envs id =
      some (.function (.create fn (slots.thisMode == .lexical) slots.scope none)) :=
    EnvironmentRecords.at_store
  have last : start.envs slots.scope = some (.function outer) := by
    exact (EnvironmentRecords.elsewhere different).trans outside
  have path : EnvironmentRecords.Receiver start id slots.scope (.function outer) := by
    refine .skip here ?_ rfl (.here last ?_)
    · rw [shape.lexical];rfl
    simp [Environment.hasThis,FunctionEnv.hasThis,bound]
  have value : getThisBinding (.function outer) = Program.done (.object holder) := by
    simp [getThisBinding,FunctionEnv.getThis,FunctionEnv.hasThis,bound,Program.fromResult]
  intro after out
  rw [EnvironmentRecords.resolve_this_iff]
  constructor
  · rintro ⟨j,t,⟨ctx,eid,stack,lex,chain⟩,run⟩
    change some (Callable.context home fn slots id) = some ctx at stack
    cases stack
    change some id = some eid at lex
    cases lex
    obtain ⟨rfl,rfl⟩ := path.unique chain
    rw [value] at run
    exact ArrayInstances.done_iff.mp run
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,⟨_,_,rfl,rfl,path⟩,by rw [value];exact .done⟩

theorem delete_here (atI : OrdinaryAt δ h holder c)
    (own : c.base.own (.str name) = some p) (configurable : p.configurable = true) :
    Exact δ h (invoke holder (.delete (.str name)))
      (h.set holder {c with base := c.base.remove (.str name)}) true := by
  intro last out
  rw [StringInstances.invoke_iff atI.live (p := saveChange _ _ _)
    (atI.methods (.delete (.str name)) True.intro)]
  simp only [Ordinary.delete,own,configurable,↓reduceIte]
  exact commit atI.live (true,c.base.remove (.str name)) last out

private theorem read_value (r : Realm) (v : Value) : getValue r (.value v) = pure v := rfl
private theorem remove (r : Realm) (i : ObjectId) (k : JSString) :
    deleteOperand r (.ref (evaluatePropertyAccessWithIdentifierKey (.object i) k true)) =
      Program.bind (invoke i (.delete (.str k))) (fun yes =>
        if !yes && true then Program.bind (Program.raise .typeError : Program Bool) (fun b => pure b)
        else pure yes) := by
  simp only [deleteOperand,evaluatePropertyAccessWithIdentifierKey,toObject,referenceKey,Bind.bind,
    Program.done,Ecma262.Runtime.Program.pure_bind]
  rfl

theorem delete_body (receiver : Exact δ h resolveThisBinding h (.object holder))
    (del : Exact δ h (invoke holder (.delete (.str name))) f true) :
    Exact δ h (exposeThrow home (finish (deletion home name))) f (.boolean true) := by
  apply show ∀ {p : Program Value}, Exact δ h p f (.boolean true) →
      Exact δ h (exposeThrow home p) f (.boolean true) from by
    intro p run last out
    cases out with
    | ok => rw [BufferConstructors.exposed_ok,run]
    | error => simp [CollectionAbrupt.expose_error,run _ _]
  intro last out
  simp only [finish,deletion,returnStatement,evalValue,member,unary,Bind.bind,
    Program.bind_assoc,ProxyAudit.exact_bind receiver,Ecma262.Runtime.Program.pure_bind,read_value,remove]
  rw [ProxyAudit.exact_bind del]
  exact ArrayInstances.done_iff


theorem keep_here (atI : OrdinaryAt δ h holder c)
    (own : c.base.own (.str name) = some p) (fixed : p.configurable = false) :
    Exact δ h (invoke holder (.delete (.str name))) h false := by
  intro last out
  rw [StringInstances.invoke_iff atI.live (p := saveChange _ _ _)
    (atI.methods (.delete (.str name)) True.intro)]
  simp only [Ordinary.delete,own,fixed,Bool.false_eq_true,↓reduceIte]
  exact commit atI.live (false,c.base) last out

theorem fixed_body (receiver : Exact δ h resolveThisBinding h (.object holder))
    (del : Exact δ h (invoke holder (.delete (.str name))) mid false)
    {result : Outcome Value} :
    Runs δ h (exposeThrow home (finish (deletion home name))) f result ↔
      ∃ err, mid.objects err = none ∧ f = mid.set err (errorCell (home.errorProto (.native .typeError))) ∧
        result = .error (.thrown (.object err)) := by
  have raw : ∀ last out, Runs δ h (finish (deletion home name)) last out ↔
      last = mid ∧ out = .error (.fault .typeError) := by
    intro last out
    simp only [finish,deletion,returnStatement,evalValue,member,unary,Bind.bind,
      Program.bind_assoc,ProxyAudit.exact_bind receiver,Ecma262.Runtime.Program.pure_bind,read_value,remove]
    rw [ProxyAudit.exact_bind del]
    exact ArrayInstances.done_iff
  cases result with
  | ok => simp [BufferConstructors.exposed_ok,raw]
  | error =>
    rw [CollectionAbrupt.expose_error]
    simp only [raw,Except.error.injEq]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,p⟩; exact p
    rintro ⟨err,free,rfl,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,err,free,rfl,rfl⟩

end Ecma262.Runtime.CallableAudit
