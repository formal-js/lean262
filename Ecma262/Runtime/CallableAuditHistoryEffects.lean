module

public import Ecma262.Runtime.CallableAuditHistoryStore

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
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

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

structure Restored (h f : Heap) : Prop extends Move h f where
  stack : f.contexts = h.contexts

theorem Restored.refl (h : Heap) : Restored h h := ⟨.refl _,rfl⟩
theorem Restored.trans (x : Restored h t) (y : Restored t f) : Restored h f :=
  ⟨x.toMove.trans y.toMove,y.stack.trans x.stack⟩

def Clean : Outcome α → Prop
  | .error (.returned _) => False
  | _ => True

theorem clean (ok : Callable.Published ans) : Clean ans := by
  rcases ans with (_|_|_)|_ <;> first | contradiction | trivial

def Safe (δ : Dispatch) (h : Heap) (p : Program α) : Prop :=
  ∀ f out, Runs δ h p f out → Restored h f ∧ Clean out

theorem Safe.exactly {x : α} (ex : Exact δ h p t x) (stable : Restored h t) :
    Safe δ h p := by
  intro f out run
  obtain ⟨rfl,rfl⟩ := (ex _ _).mp run
  exact ⟨stable,True.intro⟩

theorem Safe.pure (x : α) : Safe δ h (.done x) := .exactly (.done _ _ _) (.refl _)

theorem Safe.fault (e : Fault) : Safe δ h (Program.raise e : Program α) := by
  intro f out run;cases run;exact ⟨.refl _,True.intro⟩

theorem Safe.bind {k : α → Program β} (head : Safe δ h p)
    (continues : ∀ t x, Restored h t → Safe δ t (k x)) : Safe δ h (p.bind k) := by
  intro f out run
  rcases Conventions.question_iff.mp run with ⟨mid,x,first,second⟩|⟨err,first,rfl⟩
  · have before := (head _ _ first).1
    obtain ⟨after,ok⟩ := continues mid x before _ _ second
    exact ⟨before.trans after,ok⟩
  obtain ⟨prev,next⟩ := head _ _ first
  rcases err with _|_|_ <;> exact ⟨prev,next⟩

theorem Safe.expose (safe : Safe δ h p) (run : Runs δ h (exposeThrow home p) f ans) :
    Restored h f ∧ Callable.Published ans := by
  cases ans with
  | ok => exact ⟨(safe _ _ (BufferConstructors.exposed_ok.mp run)).1,True.intro⟩
  | error =>
    obtain ⟨_,raw,step,after⟩ := CollectionAbrupt.expose_error.mp run
    obtain ⟨prior,valid⟩ := safe _ _ step
    cases raw with
    | returned => contradiction
    | thrown => obtain ⟨rfl,rfl⟩ := after;exact ⟨prior,True.intro⟩
    | fault =>
      obtain ⟨_,free,rfl,rfl⟩ := after
      exact ⟨prior.trans ⟨.grow (.alloc free _) (fun _ _ x => x),rfl⟩,True.intro⟩

def Captured (h : Heap) (i : ObjectId) : Prop :=
  ∃ env e, EnvironmentRecords.CurrentThis h env e ∧ getThisBinding e = .done (.object i)

theorem Captured.setup (shape : Concise slots) (fresh : h.envs id = none)
    (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) :
    Captured (afterSetup h home fn slots args id it) holder := by
  let start := afterSetup h home fn slots args id it
  have different : slots.scope ≠ id := by rintro eq;rw [eq,fresh] at outside;contradiction
  have here : start.envs id =
      some (.function (.create fn (slots.thisMode == .lexical) slots.scope none)) :=
    EnvironmentRecords.at_store
  have last : start.envs slots.scope = some (.function outer) :=
    (EnvironmentRecords.elsewhere different).trans outside
  refine ⟨slots.scope,.function outer,⟨_,id,rfl,rfl,.skip here ?_ rfl (.here last ?_)⟩,?_⟩
  · rw [shape.lexical];rfl
  · simp [Environment.hasThis,FunctionEnv.hasThis,bound]
  simp [getThisBinding,FunctionEnv.getThis,FunctionEnv.hasThis,bound,Program.fromResult]

theorem Captured.later (start : Captured h i) (move : Restored h f) : Captured f i := by
  obtain ⟨env,e,⟨ctx,j,top,lex,path⟩,value⟩ := start
  refine ⟨env,e,⟨ctx,j,by rw [move.stack];exact top,lex,?_⟩,value⟩
  clear lex value
  induction path with
  | here found yes => exact .here (move.envs _ _ found) yes
  | skip found no next _ ih => exact .skip (move.envs _ _ found) no next ih

theorem Captured.resolve (cap : Captured h i) : Exact δ h resolveThisBinding h (.object i) := by
  obtain ⟨env,e,⟨ctx,j,top,lex,path⟩,value⟩ := cap
  intro f out
  rw [EnvironmentRecords.resolve_this_iff]
  constructor
  · rintro ⟨_,_,⟨_,_,stack,scope,other⟩,run⟩
    rw [top] at stack;cases stack
    rw [lex] at scope;cases scope
    obtain ⟨rfl,rfl⟩ := path.unique other
    rw [value] at run
    exact ArrayInstances.done_iff.mp run
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,⟨_,_,top,lex,path⟩,by rw [value];exact .done⟩

end Ecma262.Runtime.CallableAudit.Nested
