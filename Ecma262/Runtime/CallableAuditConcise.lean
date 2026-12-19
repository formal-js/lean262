module

public import Ecma262.Runtime.CallableAuditHistory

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

variable {slots : FunctionSlots} {args : List Value} {id : EnvId} {body : Statement}
  {result : Outcome Value}

structure Concise (slots : FunctionSlots) : Prop where
  ordinary : slots.classConstructor = false
  lexical : slots.thisMode = .lexical
  strict : slots.strict = true
  field : slots.fieldInitializerName = none
  sync : slots.asynchronous = false
  symbol : slots.code.symbol = some .ConciseBody
  width : slots.code.children.length = 1

def code (body : Statement) : FunctionCode := ⟨[],{run := body}⟩

def frame (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots) (id : EnvId) :=
  Callable.push home fn slots none h id

def iteratorCell (home : Realm) : Cell :=
  {base := Ordinary.create (some home.iteratorProto),generatorSlots := some {asynchronous := false}}

def afterSetup (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (id : EnvId) (it : ObjectId) : Heap :=
  let frame' : GeneratorFrame :=
    ⟨{realm := home,generator := some it,origin := slots.origin},fun _ => listIteratorBody home args⟩
  ((frame h home fn slots id).set it (iteratorCell home)).storeFrame it (some frame')

private def Replaced (h f : Heap) : {β : Type} → Command β → Outcome β → Prop
  | _, .replaceContexts stack, out => f = {h with contexts := stack} ∧ out = .ok ()
  | _, .replaceTop ctx, out => f = {h with contexts := ctx :: h.contexts.tail} ∧ out = .ok ()
  | _, _, _ => True

private theorem replaced {cmd : Command α} {ans : Outcome α} (step : Executes δ h cmd f ans) :
    Replaced h f cmd ans := by
  cases step <;> first | trivial | exact ⟨rfl,rfl⟩

private theorem resolve {x : α} {ans : Outcome α}
    (step : Executes δ h (.resolve (some x)) f ans) : f = h ∧ ans = .ok x := by
  obtain ⟨_,eq,rfl,rfl⟩ := EnvironmentRecords.evidence step
  cases eq;exact ⟨rfl,rfl⟩

private theorem allocated {u : Cell} {ans : Outcome ObjectId}
    (step : Executes δ h (.newObject u) f ans) :
    ∃ it, h.objects it = none ∧ f = h.set it u ∧ ans = .ok it :=
  ArrayInstances.alloc_iff.mp (.step step .done)

/-- Arguments are never observed by a parameterless concise arrow.
Even the empty list allocates the list iterator and stores its frame.
All effects and freshness conditions are retained in both directions. -/
theorem instantiate {out : Outcome Unit} (shape : Concise slots) :
    Runs δ (frame h home fn slots id)
      (functionDeclarationInstantiation home fn slots (code body) args) f out ↔
      ∃ it, h.objects it = none ∧ h.generators it = none ∧
        f = afterSetup h home fn slots args id it ∧ out = .ok () := by
  simp only [functionDeclarationInstantiation,shape.lexical,shape.strict,code]
  constructor
  · intro exec
    cases exec;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := resolve x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := resolve x
    cases next;rename_i x next;obtain ⟨it,free,rfl,rfl⟩ := allocated x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := resolve x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := replaced x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := replaced x
    cases next;rename_i fresh next
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := replaced x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
    cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := replaced x
    cases next
    exact ⟨it,free,fresh,rfl,rfl⟩
  · rintro ⟨it,free,fresh,rfl,rfl⟩
    refine .step .contexts (.step .resolve (.step .resolve ?_))
    refine .step (.alloc free) (.step .contexts (.step .resolve ?_))
    refine .step .contexts (.step .replaceContexts ?_)
    refine .step .contexts (.step .replaceContexts (.saveGenerator fresh ?_))
    exact .step .replaceContexts (.step .contexts (.step .replaceTop .done))

end Ecma262.Runtime.CallableAudit
