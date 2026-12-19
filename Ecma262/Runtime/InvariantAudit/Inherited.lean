module

public import Ecma262.Runtime.InvariantAudit.InheritedMethods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Inherited
open Invariants Callable
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger} {k : Key} {p : Property} {d : Descriptor}
open TemplateAudit (Exact)
variable {i : ObjectId} {result : Option Property}
local notation "D" => engine r opts host sort

/-- No traversal preconditions, even for a proposed new prototype.
The SetPrototypeOf proof scans whatever chain the proposal reaches. -/
def Direct : Observation → Prop
  | .answer _ (.has _) _ | .answer _ (.get ..) _ | .answer _ (.set ..) _
  | .answer _ (.call ..) _ | .answer _ (.construct ..) _ => False
  | _ => True

def Selected (P : ObjectId → Prop) : Observation → Prop
  | .answer i _ _ => P i

theorem direct_histories (z : Targets opts P h) {trace : List Invocation}
    (exec : Trace r D (fun _ => False) h trace f)
    (ops : ∀ step ∈ trace, Selected P step.event ∧ Direct step.event) :
    Inherited.Result D initial h trace f ∧ Targets opts P f := by
  have safe : ∀ step ∈ trace, Scope P D step := by
    intro step mem
    obtain ⟨selected,direct⟩ := ops _ mem
    obtain ⟨_,_,ev⟩ := step
    cases ev with
    | answer _ m =>
      cases m <;> first | contradiction | exact ⟨selected,True.intro,fun no => (no True.intro).elim⟩
  have proof := (Inherited.ecma_histories z exec safe).1
  exact ⟨proof,proof.move.targets z⟩

/-- The selected functions can be called arbitrarily often. Parameter
and code restrictions concern initial slots only. No conditions on
executing such calls need to be supplied at intermediate heaps. -/
def Allowed (P : ObjectId → Prop) (δ : Dispatch) (step : Invocation) : Prop :=
  match step.event with
  | .answer i m _ => P i ∧ Lookup δ step.before i m ∧ NoConstruct step.event

theorem carry (z : Targets opts P h) (change : Change h f)
    (p : SimpleCalls opts P h) : SimpleCalls opts P f := by
  intro i u s home code mem live kind realm compiled
  obtain ⟨cell,old,_⟩ := z i mem
  obtain ⟨_,next,_⟩ := change _ _ old
  rw [live] at next;cases next;exact p _ _ s home code mem old kind realm compiled

private theorem allow (step : Invocation) (z : Targets opts P step.before)
    (p : SimpleCalls opts P step.before)
    (exec : realized r D step) (inputs : Allowed P D step) : Scope P D step := by
  obtain ⟨_,_,ev⟩ := step
  cases ev with
  | answer i method result =>
    obtain ⟨mem,lookup,nc⟩ := inputs
    refine ⟨mem,lookup,?_⟩
    intro notCommon
    cases method <;> try exact (notCommon True.intro).elim
    case construct => contradiction
    case call recv args =>
      obtain ⟨_,⟨cell,live,active⟩,_⟩ := exec.1
      cases (z.atObject mem live).1 with
      | plain plain =>
        have yes : cell.callable = true := active
        simp [plain.noCall] at yes
      | function kind _ ready =>
        obtain ⟨home,code,realm,compiled⟩ := ready
        exact (permit_call live kind realm compiled recv args).mpr
          ((p _ _ _ _ _ mem live kind realm compiled).framed recv args)

private theorem permissions {trace : List Invocation}
    (run : Trace r D (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Allowed P D step) (z : Targets opts P h)
    (simple : SimpleCalls opts P h) : ∀ step ∈ trace, Scope P D step := by
  induction run with
  | nil => simp
  | @cons step tail finish head _ ih =>
    have exec := head.resolve_right id
    have scope := allow step z simple exec (safe _ (.head _))
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact scope
    have move := (Inherited.checked step exec scope z (seen := initial) (fun _ => .inl rfl)).change
    exact ih (fun _ m => safe _ (.tail _ m)) (move.targets z) (carry z move simple) _ mem

theorem simple_histories {trace : List Invocation}
    (run : Trace r D (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Allowed P D step) (z : Targets opts P h)
    (simple : SimpleCalls opts P h) :
    Inherited.Result D initial h trace f ∧
      ∀ t u, P t → f.objects t = some u → MethodTable r opts D f t u (fun _ => False) :=
  Inherited.ecma_histories z run (permissions run safe z simple)

open FunctionDefinitionAudit FunctionPrototype

theorem created_histories {ctx : ExecutionContext} (top : h.contexts.head? = some ctx)
    (ins : Installed ctx.realm h) (t : OrdinaryFunctionSyntax)
    (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv)
    (compiled : compileFunction ctx.realm (slots h ctx t lexical env priv) opts = .ok code)
    (create : Runs D h (ordinaryFunctionCreate ctx.realm.functionProto t.source t.params t.body
      t.strict lexical env priv t.asynchronous (some t.path) t.sourceFlags) f (.ok i))
    {trace : List Invocation}
    (exec : Trace r D (fun _ => False) f trace g)
    (ops : ∀ step ∈ trace, Scope (· = i) D step) :
    Inherited.Result D initial f trace g ∧ ∃ u, g.objects i = some u ∧
      u.flavor = .function (slots h ctx t lexical env priv) ∧ MethodTable r opts D g i u (fun _ => False) := by
  obtain ⟨_,targets,_⟩ := Inherited.created top ins t lexical env priv compiled create
  obtain ⟨ok,tables⟩ := Inherited.ecma_histories targets exec ops
  obtain ⟨_,_,rfl,eq⟩ := (create_iff top t ctx.realm.functionProto lexical env priv).mp create
  cases eq
  obtain ⟨_,live,_⟩ := ok.move _ _ (created_get ..)
  exact ⟨ok,_,live,rfl,tables _ _ rfl live⟩

end Ecma262.Runtime.InvariantAudit.Inherited
