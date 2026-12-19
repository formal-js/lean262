module

public import Ecma262.Runtime.InvariantAudit.CallableHistories

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

/-- The administrative operations of a call can allocate fresh objects,
install environment records, switch contexts and capture a suspended
iterator. No one of these commands can mutate a pre-existing object. -/
private def Admin : {β : Type} → Command β → Prop
  | _, .newEnv _ | _, .contexts | _, .replaceContexts _ | _, .replaceTop _
  | _, .readEnv _ | _, .writeEnv .. | _, .resolve _ | _, .newObject _ => True
  | _, _ => False

private def Reply : {β : Type} → Command β → Outcome β → Prop
  | _, .resolve slot, out => ∃ x, slot = some x ∧ out = .ok x
  | _, _, out => ∃ x, out = .ok x

private theorem admin {op : Command α} {ans : Outcome α} (step : Executes δ h op f ans) :
    Admin op → Extends h f ∧ Reply op ans := by
  cases step <;> intro ok <;> first | contradiction | exact ⟨.refl _,_,rfl⟩
                                    | exact ⟨fun _ _ live => live,_,rfl⟩ | skip
  case resolve => exact ⟨.refl _,_,rfl,rfl⟩
  case alloc free => exact ⟨.alloc free _,_,rfl⟩

/-- A sufficient program criterion independent of any heap or dispatch.
No postulate about the behavior of an arbitrary callback is necessary. -/
private inductive Thin : Program α → Prop where
  | done {out : Outcome α} (ok : Host.normalOrThrow out = true) : Thin (.endWith out)
  | step {cmd : Command β} (act : Admin cmd) (next : ∀ out, Reply cmd out → Thin (k out)) :
    Thin (.step cmd k)
  | save (rest : Thin (k (.ok ()))) : Thin (.saveGenerator g ctx task k)

private theorem thin_frame {p : Program α} (proof : Thin p) : Framed P δ h p := by
  induction proof generalizing h with
  | done ok =>
    intro f out run
    cases run; exact ⟨.grow (.refl _),ok⟩
  | save _ ih =>
    intro f out run
    cases run with
    | saveGenerator _ more =>
      obtain ⟨move,ok⟩ := ih _ _ more
      refine ⟨.thenDo ?_ move,ok⟩
      exact .grow (fun _ _ live => live)
  | step _ _ ih =>
    intro f out run
    cases run with
    | step exec more =>
      obtain ⟨grow,ans⟩ := admin exec (by assumption)
      obtain ⟨move,ok⟩ := ih _ ans _ _ more
      exact ⟨.thenDo (.grow grow) move,ok⟩

private theorem adminStep {β : Type} {cmd : Command β} {k : Outcome β → Program α} (op : Admin cmd)
    (next : ∀ x, Thin (k (.ok x))) : Thin (.step cmd k) := by
  refine .step op ?_
  intro out reply
  cases cmd <;> first | contradiction | (obtain ⟨x,rfl⟩ := reply;exact next x) | skip
  obtain ⟨x,_,rfl⟩ := reply;exact next x

/-- Calling an ordinary class constructor without new prepares the
context and raises a TypeError without evaluating the class body,
for arbitrary code, arguments, receiver and host. -/
theorem class_call (isClass : slots.classConstructor = true) (body : FunctionCode)
    (recv : Value) (args : List Value) :
    Framed P δ h (ordinaryCall home o slots body recv args) := by
  apply thin_frame
  apply adminStep; · exact True.intro
  intro env
  simp only [Program.bind,isClass,↓reduceIte]
  apply adminStep; · exact True.intro
  intro caller
  apply adminStep; · exact True.intro
  intro _
  apply adminStep; · exact True.intro
  intro err
  apply adminStep; · exact True.intro
  intro _
  exact .done rfl

private theorem resolve {β : Type} {slot : Option β} {k : Outcome β → Program α}
    (rest : ∀ x, slot = some x → Thin (k (.ok x))) : Thin (.step (.resolve slot) k) := by
  refine .step True.intro ?_
  rintro _ ⟨x,yes,rfl⟩;exact rest x yes

private theorem stop {β : Type} {k : Outcome β → Program α} :
    Thin (.step (.resolve (none : Option β)) k) := resolve (fun _ bad => nomatch bad)

private theorem Thin.bind {p : Program α} {k : α → Program β} (prog : Thin p)
    (more : ∀ x, Thin (k x)) : Thin (p.bind k) := by
  induction prog with
  | @done out good =>
    cases out with
    | ok => exact more _
    | error e => cases e <;> first | contradiction | exact .done rfl
  | step op _ ih => exact .step op ih
  | save _ ih => exact .save ih

private theorem Thin.capture {p : Program α} {k : Outcome α → Program β} (prog : Thin p)
    (more : ∀ x, Host.normalOrThrow x = true → Thin (k x)) : Thin (p.capture.bind k) := by
  induction prog with
  | done good => exact more _ good
  | step op _ ih => exact .step op ih
  | save _ ih => exact .save ih

private theorem Thin.expose {p : Program α} (prog : Thin p) : Thin (exposeThrow r p) := by
  unfold exposeThrow
  apply Thin.capture prog
  intro ans valid
  cases ans with
  | ok => exact .done rfl
  | error e =>
    cases e with
    | thrown => exact .done rfl
    | returned => contradiction
    | fault =>
      apply adminStep; · exact True.intro
      intro _;exact .done rfl

private theorem Thin.context {p : Program α} {ctx : ExecutionContext} (prog : Thin p) :
    Thin (withContext ctx p) := by
  unfold withContext
  apply adminStep; · exact True.intro
  intro caller
  apply adminStep; · exact True.intro
  intro _
  apply Thin.capture prog
  intro result ok
  apply adminStep; · exact True.intro
  intro _;exact .done ok

private theorem start (g : ObjectId) (task : Statement) : Thin (generatorStart g task) := by
  apply adminStep; · exact True.intro
  intro saved
  cases saved
  · exact stop
  apply adminStep; · exact True.intro
  intro _
  exact .save (.done rfl)

private theorem iterator (r : Realm) (args : List Value) :
    Thin (createListIteratorRecord r args) := by
  unfold createListIteratorRecord createIteratorFromClosure
  apply Thin.bind (k := _)
  · apply adminStep; · exact True.intro
    intro gen
    apply adminStep; · exact True.intro
    intro contexts
    apply adminStep; · exact True.intro
    intro current
    apply Thin.bind (Thin.context (start gen _))
    intro _;exact .done rfl
  intro _;exact .done rfl

private theorem params (r : Realm) (args : List Value) (env : EnvId) :
    Thin (bindParameters r [] args env false true) := by
  unfold bindParameters
  apply Thin.bind (iterator r args)
  intro _;exact .done rfl

private theorem instantiate {slots : FunctionSlots}
    (lexical : slots.thisMode = .lexical) (strict : slots.strict = true)
    (v : Value) (args : List Value) :
    Thin (functionDeclarationInstantiation home o slots ⟨[],{run := .done (.returnValue v)}⟩ args) := by
  simp only [functionDeclarationInstantiation,lexical,strict]
  apply adminStep; · exact True.intro
  intro stack
  apply adminStep; · exact True.intro
  intro ctx
  apply adminStep; · exact True.intro
  intro id
  apply Thin.bind (params _ _ id)
  intro _
  apply adminStep; · exact True.intro
  intro final
  cases final
  · exact stop
  apply adminStep; · exact True.intro
  intro _
  exact .done rfl

/-- Strict parameterless concise arrows with a pure result. Arbitrary
arguments still trigger creation of the list iterator; that allocation
and its suspended generator are included in this proof. -/
theorem concise_call {slots : FunctionSlots}
    (ordinary : slots.classConstructor = false) (lexical : slots.thisMode = .lexical)
    (strict : slots.strict = true) (field : slots.fieldInitializerName = none)
    (async : slots.asynchronous = false) (symbol : slots.code.symbol = some .ConciseBody)
    (len : slots.code.children.length = 1) (v recv : Value) (args : List Value) :
    Framed P δ h (ordinaryCall home o slots ⟨[],{run := .done (.returnValue v)}⟩ recv args) := by
  apply thin_frame
  apply adminStep; · exact True.intro
  intro env
  simp only [Program.bind,ordinary,↓reduceIte, Bool.false_eq_true]
  apply Thin.context
  apply Thin.expose
  simp only [ordinaryCallBindThis,evaluateFunctionBody,lexical,field,async,symbol,len]
  apply Thin.bind (instantiate (home := home) (o := o) lexical strict v args)
  intro _
  exact .done rfl

private theorem this_binding (e : Environment) : Thin (getThisBinding e) := by
  cases e <;> first | exact stop | exact .done rfl | skip
  case function =>
    dsimp only [getThisBinding]
    split
    · unfold Program.fromResult;split <;> exact .done rfl
    exact stop

/-- Return-object precedence, the base constructor fallback and the
derived constructor's check of an initialized this binding do not
mutate any existing object or leak a generator return completion. -/
theorem finish_constructor (initial : Option ObjectId) (id : EnvId) (v : Value) :
    Framed P δ h (constructorResult initial id v) := by
  apply thin_frame
  cases v <;> cases initial <;> first | exact .done rfl | skip
  apply adminStep; · exact True.intro
  intro env
  apply Thin.bind (this_binding env)
  intro answer;cases answer <;> first | exact stop | exact .done rfl

private theorem assign (id : EnvId) (v : Value) : Thin (bindThisValue id v) := by
  apply adminStep; · exact True.intro
  intro env
  cases env <;> try exact stop
  case function fn =>
    by_cases has : fn.hasThis
    · simp only [Program.bind,has,↓reduceDIte,Program.fromResult]
      cases result : fn.bindThis v has
      · exact .done rfl
      apply adminStep; · exact True.intro
      intro _;exact .done rfl
    simp only [Program.bind,has]
    exact stop

private theorem box (r : Realm) (v : Value) : Thin (toObject r v) := by
  cases v <;> first | exact .done rfl | skip
  all_goals apply adminStep; · exact True.intro
  all_goals intro _; exact .done rfl

private theorem global (id : EnvId) : Thin (globalRecord id) := by
  apply adminStep; · exact True.intro
  intro env; cases env <;> first | exact stop | exact .done rfl

/-- This binding cannot mutate any pre-existing object. Sloppy calls
can allocate primitive wrappers. Both strict and sloppy calls can
update the new environment's this binding. -/
theorem bind_receiver (ctx : ExecutionContext) (mode : ThisMode) (recv : Value) :
    Framed P δ h (ordinaryCallBindThis ctx mode recv) := by
  apply thin_frame
  cases mode
  · exact .done rfl
  all_goals
    apply adminStep
    · exact True.intro
    intro env
  case strict =>
    apply Thin.bind (assign env recv)
    intro _; exact .done rfl
  cases recv <;> first | apply Thin.bind (global ctx.realm.globalEnv) | apply Thin.bind (box ctx.realm _)
  all_goals intro _;apply Thin.bind (assign env _);intro _; exact .done rfl

end Ecma262.Runtime.InvariantAudit.Callable
