module

public import Ecma262.Runtime.WeakModel.Consistency
public import Ecma262.Runtime.ComparisonAudit.Consequences

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing

/-! Closed identity observations from the two examples in § Liveness.
The residual computation runs synchronously on one agent. Its result
is delivered to the observer. Each successful dereference can select a
different continuation. Thus, masking can prevent *or enable* the final
comparison or key lookup. No callback is used to decide which identities
were observed and a dereference result is not itself an observation. -/

inductive Query where
  | quiet
  | equal (left right : Value)
  | get (receiver key : Value)
  | deref (receiver : Value) (next : Value → Query)

namespace Query

variable {δ : Dispatch} {h f : Heap} {out : Outcome Value} {xs : Targets}
  {r : Realm} {recv key : Value}

abbrev Result := Heap × Outcome Value
def invalid (h : Heap) : Result := (h,.error (.fault .typeError))

def refResult (h : Heap) (xs : Targets) : Option (Option Value) → Result
  | none => invalid h
  | some none => (h,.ok .undefined)
  | some (some v) =>
      if v ∈ xs then (h,.ok .undefined)
      else ({h with keptAlive := h.keptAlive ++ [v]},.ok v)

def dereference (h : Heap) (xs : Targets) : Value → Option Result
  | .object o => (h.objects o).map fun c => refResult h xs c.weakRefTarget
  | _ => some (invalid h)

def mapResult (h : Heap) (k : Value) : Option Collections.MapData → Result
  | none => invalid h
  | some entries => (h,.ok (Collections.mapGet entries k))

def lookup (h : Heap) (key : Value) : Value → Option Result
  | .object o => (h.objects o).map fun c => mapResult h key c.mapData
  | _ => some (invalid h)

private def Step (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .read o, r => ∃ c, h.objects o = some c ∧ f = h ∧ r = .ok c
  | _, .keepAlive v, r => f = {h with keptAlive := h.keptAlive ++ [v]} ∧ r = .ok ()
  | _, _, _ => True

private theorem step {cmd : Command α} {ans} (e : Executes δ h cmd f ans) :
    Step h f cmd ans := by
  cases e <;> try trivial
  case read found => exact ⟨_,found,rfl,rfl⟩

private theorem read_iff {o : ObjectId} {k : Outcome Cell → Program Value} :
    Runs δ h (.step (.read o) k) f out ↔
      ∃ c, h.objects o = some c ∧ Runs δ h (k (.ok c)) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨c,hit,rfl,rfl⟩ := step cmd
      exact ⟨c,hit,rest⟩
  · rintro ⟨c,hit,run⟩
    exact .step (.read hit) run

private theorem finish {ans : Outcome Value} :
    Runs δ h (.endWith ans) f out ↔ some (h,ans) = some (f,out) := by
  rw [EnvironmentRecords.finish_iff]
  simp [eq_comm]

private theorem slot {target : Option Value} (ok : Compatible δ xs) :
    Runs δ h (hypotheticalDeref xs target) f out ↔
      some (refResult h xs (some target)) = some (f,out) := by
  cases target with
  | none => exact finish
  | some v =>
    by_cases mem : v ∈ xs
    · rw [masked mem,refResult,ite_eq_left mem]
      exact finish
    rw [unaffected mem,refResult,ite_eq_right mem]
    have unmasked : δ.maskedTarget v = false := Bool.eq_false_iff.mpr (fun yes => mem (ok v yes))
    rw [target_iff]
    simp [Dispatch.derefHeap,Dispatch.derefResult,unmasked,eq_comm]

theorem deref_iff (ok : Compatible δ xs) :
    Runs δ h (prototypeDeref xs recv) f out ↔ dereference h xs recv = some (f,out) := by
  cases recv <;> try exact finish
  rename_i o
  simp only [prototypeDeref,requireObject,read,Program.issue,Bind.bind,Program.bind,
    Program.done,read_iff,dereference]
  cases found : h.objects o with
  | none => simp
  | some c =>
    simp only [Option.some.injEq,exists_eq_left',Option.map_some]
    rw [←Option.some.injEq]
    cases c.weakRefTarget with
    | none => exact finish
    | some v => exact slot ok

theorem get_iff :
    Runs δ h (ClosureIterators.mapMethod r .get recv [key]) f out ↔
      lookup h key recv = some (f,out) := by
  cases recv <;> try exact finish
  rename_i o
  simp only [ClosureIterators.mapMethod,mapMethodWith,requireObject,mapEntries,
    read,Program.issue,Bind.bind,Program.bind,Program.done,read_iff,lookup]
  cases found : h.objects o with
  | none => simp
  | some c =>
    simp only [Option.some.injEq,exists_eq_left',Option.map_some]
    rw [←Option.some.injEq]
    cases c.mapData with
    | none => exact finish
    | some entries => exact finish

theorem ordinary_deref (recv : Value) :
    prototypeDeref [] recv = weakRefPrototypeDeref recv := by
  have eq : hypotheticalDeref [] = weakRefDeref := by
    funext slot
    cases slot with
    | none => rfl
    | some v => exact unaffected (by simp)
  unfold prototypeDeref
  rw [eq]
  rfl

def strict (r : Realm) (x y : Value) : Program Value := do
  return .boolean (← compareExpression r (.done (.value x)) .strict (.done (.value y)))

theorem strict_eq (r : Realm) (x y : Value) :
    strict r x y = Program.done (.boolean (x.isStrictlyEqual y)) := by
  rw [ComparisonAudit.strict_symm x y]
  rfl

/-- No committed identity observation for an unused result, a failed
receiver check or a dereference. A successful Map.get still uses its key
when the returned value is undefined, including a lookup miss. -/
def used (out : Outcome Value) : Query → List Value
  | .equal x y => [x,y]
  | .get _ k => match out with | .ok _ => [k] | .error _ => []
  | _ => []

def action (r : Realm) : Query → Action
  | .quiet => .other (.done .undefined) (fun _ => False)
  | .equal x y => .strict x y
  | .get recv k => .mapGet r recv k
  | .deref recv _ => .deref recv

def resume (out : Outcome Value) : Query → Option Query
  | .deref _ next => match out with | .ok v => some (next v) | .error _ => none
  | _ => none

theorem action_uses (q : Query) (v : Value) :
    (q.action r).uses out v ↔ v ∈ q.used out := by
  cases q <;> cases out <;> simp [used,action,Action.uses]

theorem terminal {q : Query} {v : Value} (h : v ∈ q.used out) : q.resume out = none := by
  cases q <;> first | rfl | contradiction

def answer (xs : Targets) (h : Heap) : Query → Option Result
  | .quiet => some (h,.ok .undefined)
  | .equal x y => some (h,.ok (.boolean (x.isStrictlyEqual y)))
  | .get recv k => lookup h k recv
  | .deref recv _ => dereference h xs recv

theorem step_iff (q : Query) (ok : Compatible δ xs) :
    Runs δ h ((q.action r).program xs) f out ↔ q.answer xs h = some (f,out) := by
  cases q with
  | equal | quiet => exact finish
  | get => exact get_iff
  | deref => exact deref_iff ok

abbrev Observation := Heap × Outcome Value × List Value

/-- Executable evaluation at a mask, retaining the particular values
used in the final visible identity operation. An invalid heap pointer
has no derivation and is distinct from a TypeError. -/
def evaluate (xs : Targets) (h : Heap) : Query → Option Observation
  | .quiet => some (h,.ok .undefined,[])
  | .equal x y => some (h,.ok (.boolean (x.isStrictlyEqual y)),[x,y])
  | .get recv k =>
    (lookup h k recv).map fun (f,out) => (f,out,used out (.get recv k))
  | .deref recv next => do
    let (f,out) ← dereference h xs recv
    match out with
    | .error e => some (f,.error e,[])
    | .ok v => evaluate xs f (next v)

theorem unfold_eval (q : Query) (hit : q.answer xs h = some (f,out)) :
    q.evaluate xs h = match q.resume out with
      | some next => next.evaluate xs f
      | none => some (f,out,q.used out) := by
  cases q <;> simp only [answer] at hit
  · cases hit; rfl
  · cases hit; rfl
  · rw [evaluate,hit]; rfl
  · rw [evaluate,hit]; cases out <;> rfl

theorem no_eval (q : Query) (miss : q.answer xs h = none) : q.evaluate xs h = none := by
  cases q <;> simp only [answer] at miss <;> try contradiction
  · rw [evaluate,miss]; rfl
  · rw [evaluate,miss]; rfl

/-- Translation to actual runtime algorithms. The only point at which
the mask is consulted is inside the prototype's WeakRefDeref call. -/
def program (r : Realm) (xs : Targets) : Query → Program Value
  | .quiet => .done .undefined
  | .equal x y => strict r x y
  | .get recv k => ClosureIterators.mapMethod r .get recv [k]
  | .deref recv next => Program.bind (prototypeDeref xs recv) fun v => program r xs (next v)

theorem ordinary_prefix (recv : Value) (next : Value → Query) :
    program r [] (.deref recv next) =
      Program.bind (weakRefPrototypeDeref recv) fun v => program r [] (next v) := by
  rw [program,ordinary_deref]

theorem program_iff (q : Query) (ok : Compatible δ xs) :
    Runs δ h (q.program r xs) f out ↔ ∃ seen, q.evaluate xs h = some (f,out,seen) := by
  induction q generalizing h with
  | quiet =>
    rw [program,Program.done,finish,evaluate]
    simp
  | equal x y =>
    rw [program,strict_eq,Program.done,finish,evaluate]
    simp
  | get recv k =>
    rw [program,get_iff,evaluate]
    cases lookup h k recv with
    | none => simp
    | some answer => obtain ⟨m,res⟩ := answer; simp
  | deref recv next ih =>
    rw [program,Conventions.question_iff,evaluate]
    simp only [deref_iff ok,ih]
    cases dereference h xs recv with
    | none => simp
    | some answer =>
      obtain ⟨m,res⟩ := answer
      cases res <;> simp [eq_comm,and_assoc]

end Query
end Ecma262.Runtime.WeakModel
