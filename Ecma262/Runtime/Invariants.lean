module

public import Ecma262.Runtime.Invariants.Inputs

@[expose] public section

namespace Ecma262.Runtime.Invariants

/-- A query is observable if the corresponding internal method can
actually return that answer. The query may run user code. In particular,
ordinary backing storage is not a substitute for an exotic GetOwnProperty. -/
def reports (δ : Dispatch) (h : Heap) (o : ObjectId) (m : Method α) (answer : α) : Prop :=
  ∃ finish, Runs δ h (invoke o m) finish (.ok answer)

def observableOwn (δ : Dispatch) (h : Heap) (o : ObjectId) (k : Key) : Prop :=
  ∃ p, reports δ h o (.own k) (some p)

/-- An exception is not an observation of absence. With effectful
queries the two branches can lead to different heaps. A missing own
property is established here only if absence can be reported and no
own descriptor can be observed from that state. Previously *observed*
absence is always checked by the ledger, without this qualification. -/
def absent (δ : Dispatch) (h : Heap) (o : ObjectId) (k : Key) : Prop :=
  reports δ h o (.own k) none ∧ ¬ observableOwn δ h o k

/-- Pointwise obligations that cannot be decided by a finite list of
answers alone. In particular, on a closed object all and only observable
own keys are required, including configurable keys never queried in the
trace. An ownKeys trap may run user code before returning the list. -/
def closedResult (δ : Dispatch) (before after : Heap) (o : ObjectId) :
    Method α → α → Prop
  | .setProto p, true => ∀ actual, reports δ before o .getProto actual → actual = p
  | .defineOwn k _, true => ¬ absent δ before o k
  | .ownKeys, keys => ∀ k, k ∈ keys ↔ observableOwn δ after o k
  | _, _ => True

def normalResult (h : Heap) : Method α → α → Prop
  | .own _, some p => populated h p
  | _, _ => True

/-- Both heaps belong to the invocation itself. Any abrupt completion
must be exposed as a throw before entering the observation history. -/
structure Invocation where
  before : Heap
  after : Heap
  event : Observation

/-- Only the pre-call heap determines whether the arguments belong
to the method's specified domain. The outcome is unconstrained here. -/
def Invocation.inDomain (step : Invocation) : Prop :=
  match step.event with
  | .answer _ m _ => wellTyped step.before m

/-- Underlying operational evidence, before restricting raw Lean
arguments to the input types in the internal method tables. -/
def rawRealized (r : Realm) (δ : Dispatch) (step : Invocation) : Prop :=
  match step.event with
  | .answer o m result =>
    let caller := (step.before.contexts.head?.map ExecutionContext.realm).getD r
    essential m = true ∧
    (∃ c, step.before.objects o = some c ∧ hasMethod c m = true) ∧
    Runs δ step.before (exposeThrow caller (invoke o m)) step.after result

def realized (r : Realm) (δ : Dispatch) (step : Invocation) : Prop :=
  rawRealized r δ step ∧ step.inDomain

def boundary (δ : Dispatch) (seen : Ledger) (step : Invocation) : Prop :=
  match step.event with
  | .answer o m result =>
    (∃ c, step.before.objects o = some c ∧ hasMethod c m = true ∧
      (c.constructor = true → c.callable = true)) ∧
    match result with
    | .error (.thrown _) => True
    | .error _ => False
    | .ok x =>
      normalResult step.after m x ∧
      ((seen o).closed = true → closedResult δ step.before step.after o m x)

/-- A trace may start with observations made before the segment under
review. The pre- and postconditions are attached to each event, so that
a reentrant call can be checked at its actual observation point too. -/
def obligations (δ : Dispatch) : Ledger → List Invocation → Prop
  | _, [] => True
  | seen, step :: rest =>
    boundary δ seen step ∧ obligations δ (advance seen step.event) rest

def respects (δ : Dispatch) (seen : Ledger) (trace : List Invocation) : Prop :=
  checkFrom seen (trace.map Invocation.event) = true ∧ obligations δ seen trace

/-- Sequential histories require adjacent endpoints to agree. Additional
interfaces must be checked by the same rules. The extra relation gives
the semantics of their actual operations, not a waiver of any invariant. -/
inductive Trace (r : Realm) (δ : Dispatch) (additional : Invocation → Prop) :
    Heap → List Invocation → Heap → Prop where
  | nil : Trace r δ additional h [] h
  | cons (executed : realized r δ step ∨ additional step)
      (rest : Trace r δ additional step.after tail finish) :
      Trace r δ additional step.before (step :: tail) finish

section Domain
variable {r : Realm} {δ : Dispatch} {h f : Heap} {trace : List Invocation}

theorem Trace.inputs (run : Trace r δ (fun _ => False) h trace f) :
    ∀ step ∈ trace, Invocation.inDomain step := by
  induction run with
  | nil => simp
  | cons first _ ih =>
    intro step mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact (first.resolve_right id).2
    exact ih _ later

/-- The raw interface here is an additional interface. It stays subject
to the same result and history obligations as every other interface. -/
theorem Trace.toRaw (run : Trace r δ (fun _ => False) h trace f) :
    Trace r δ (rawRealized r δ) h trace f := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons (.inl (first.resolve_right id)) ih

theorem Trace.ofRaw (run : Trace r δ (rawRealized r δ) h trace f)
    (typed : ∀ step ∈ trace, Invocation.inDomain step) :
    Trace r δ (fun _ => False) h trace f := by
  induction run with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (.inl ⟨first.elim And.left id,typed _ (.head _)⟩)
      (ih (fun _ mem => typed _ (.tail _ mem)))

/-- Every raw trace with well-typed arguments is still in scope, with
identical events, results and heaps. This includes throwing runs. -/
theorem trace_iff_raw : Trace r δ (fun _ => False) h trace f ↔
    Trace r δ (rawRealized r δ) h trace f ∧ ∀ step ∈ trace, Invocation.inDomain step :=
  ⟨fun run => ⟨run.toRaw,run.inputs⟩,fun ⟨run,typed⟩ => run.ofRaw typed⟩

end Domain

/-- An absence established from the set of possible answers in a
state constrains future successes, even if the actual run never asked
the question there. A later throw cannot erase that information. -/
def missingOK (o : ObjectId) (k : Key) : Observation → Prop
  | .answer t (.own j) (.ok p) => t = o → j = k → p = none
  | .answer t (.defineOwn j _) (.ok true) => t = o → j ≠ k
  | .answer t .ownKeys (.ok ks) => t = o → k ∉ ks
  | _ => True

def persistentAbsence (δ : Dispatch) : Ledger → List Invocation → Prop
  | _, [] => True
  | seen, step :: rest =>
    (∀ o k, (seen o).closed = true → absent δ step.before o k →
      ∀ later ∈ step :: rest, missingOK o k later.event) ∧
    persistentAbsence δ (advance seen step.event) rest

/-- The executable history check and the observational obligations are
both required. Quantifying over arbitrary finite histories includes
every finite prefix of a nonterminating sequence of calls. This is a
conformance condition on an implementation, not an assumption about
all Dispatch values (host code can violate it). -/
def essentialInvariants (r : Realm) (δ : Dispatch) (start : Heap)
    (additional : Invocation → Prop := fun _ => False) : Prop :=
  ∀ trace finish, Trace r δ additional start trace finish →
    respects δ initial trace ∧ persistentAbsence δ initial trace

theorem obligations_append (δ : Dispatch) (seen : Ledger) (xs ys : List Invocation) :
    obligations δ seen (xs ++ ys) ↔
      obligations δ seen xs ∧ obligations δ ((xs.map Invocation.event).foldl advance seen) ys := by
  induction xs generalizing seen with
  | nil => simp [obligations]
  | cons step xs ih => simp [obligations,ih,and_assoc]

theorem respects_append (δ : Dispatch) (seen : Ledger) (xs ys : List Invocation) :
    respects δ seen (xs ++ ys) ↔
      respects δ seen xs ∧ respects δ ((xs.map Invocation.event).foldl advance seen) ys := by
  simp only [respects,List.map_append,check_append,Bool.and_eq_true,obligations_append]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

/-- Identity of the GetPrototypeOf algorithm in the standard dispatcher.
Immutable-prototype objects use ordinary reads. A host may install an
ordinary read on an otherwise exotic object. -/
def ordinaryReader (host : Host) (o : ObjectId) (c : Cell) : Prop :=
  match c.flavor with
  | .hostExotic => host.ordinaryGetPrototypeOf o = true
  | .immutablePrototype => True
  | _ => implementation (family c) .getProto = .ordinary

/-- The enforceable segment of a prototype chain ends at null or the first
non-ordinary prototype reader. Finiteness is a recommendation. -/
inductive OrdinaryChain (host : Host) (h : Heap) : Option ObjectId → Prop where
  | root : OrdinaryChain host h none
  | boundary (live : h.objects o = some c) (overridden : ¬ordinaryReader host o c) :
      OrdinaryChain host h (some o)
  | next (live : h.objects o = some c) (ordinaryGet : ordinaryReader host o c)
      (tail : OrdinaryChain host h c.base.prototype) : OrdinaryChain host h (some o)

/-- State predicates for the exotic families whose slot contracts are
specified here. Other families have separate slot specifications. -/
def exoticSlots (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell) : Prop :=
  match c.flavor with
  | .array => arrayObject c
  | .string s => stringObject δ h o c s
  | .bound .. => boundFunction h c
  | .proxy (some _) => activeProxy h c
  | _ => True

def exoticTransition (revocable : ObjectId → Prop) (h h' : Heap) : Prop :=
  ∀ o c, h.objects o = some c → exotic c = true →
    ∃ c', h'.objects o = some c' ∧ family c' = family c ∧
      match c.flavor with
      | .immutablePrototype => immutablePrototypeTransition c c'
      | .proxy _ => proxyTransition (revocable o) c c'
      | .string s => c'.flavor = .string s
      | .bound f t args => c'.flavor = .bound f t args
      | _ => True

/-- Conformance at the initial heap and at each reachable boundary.
Every prefix of a Trace is again a Trace, so these conditions apply
also at intermediate states. Additional interfaces are subject to
the same temporal constraints and preservation obligations. -/
structure ObjectBehaviors (r : Realm) (opts : ScriptSyntax.Options) (δ : Dispatch)
    (start : Heap) (additional : Invocation → Prop) (revocable : ObjectId → Prop)
    (unsupported : Heap → ObjectId → {α : Type} → Method α → Prop) : Prop where
  essential : essentialInvariants r δ start additional
  tables : ∀ trace finish, Trace r δ additional start trace finish →
    ∀ o c, finish.objects o = some c →
      MethodTable r opts δ finish o c (unsupported finish o) ∧ exoticSlots δ finish o c
  preservation : ∀ trace finish, Trace r δ additional start trace finish →
    ∀ step ∈ trace, ordinaryTransition step.before step.after ∧
      exoticTransition revocable step.before step.after

end Ecma262.Runtime.Invariants
