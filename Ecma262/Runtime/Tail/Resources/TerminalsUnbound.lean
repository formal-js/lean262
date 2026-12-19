module

public import Ecma262.Runtime.Tail.Resources.TerminalsDepth

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (Site around stacked)
open Effects (Target)
open InvariantAudit.Callable (context)
open CallableAudit (afterSetup code)
set_option maxRecDepth 12288
set_option maxHeartbeats 2300000

variable {h f : Heap} {fn it err : ObjectId} {id : EnvId} {s : FunctionSlots} {r initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {recv : Value} {args : List Value} {e : FunctionEnv} {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

/-- An arrow closing over a derived constructor's still-uninitialized
this binding skips its own lexical record. The search ends at the
uninitialized record and does not continue to any surrounding scope. -/
theorem unbound (shape : CallableAudit.Concise s)
    (stored : h.envs s.scope = some (.function e)) (unset : e.thisBinding = .uninitialized)
    (fresh : h.envs id = none) :
    let start := afterSetup h r fn s args id it
    Runs δ start resolveThisBinding f out ↔
      f = start ∧ out = .error (.fault .referenceError) := by
  intro start
  have ne : s.scope ≠ id := by rintro eq;rw [eq,fresh] at stored;contradiction
  have first : start.envs id =
      some (.function (.create fn (s.thisMode == .lexical) s.scope none)) :=
    EnvironmentRecords.at_store
  have last : start.envs s.scope = some (.function e) :=
    (EnvironmentRecords.elsewhere ne).trans stored
  have route : EnvironmentRecords.Receiver start id s.scope (.function e) := by
    refine .skip first ?_ rfl (.here last ?_)
    · rw [shape.lexical];rfl
    simp [Environment.hasThis,FunctionEnv.hasThis,unset]
  have bad : getThisBinding (.function e) = Program.raise .referenceError := by
    simp [getThisBinding,FunctionEnv.getThis,FunctionEnv.hasThis,unset,Program.fromResult]
  rw [EnvironmentRecords.resolve_this_iff]
  constructor
  · rintro ⟨j,u,⟨ctx,i,top,lex,walk⟩,read⟩
    change some (context r fn s id) = some ctx at top
    cases top
    change some id = some i at lex
    cases lex
    obtain ⟨rfl,rfl⟩ := route.unique walk
    rw [bad] at read
    have exactResult {m l : Heap} {ans res : Outcome Value}
        (p : Runs δ m (.endWith ans) l res) : l = m ∧ res = ans := by
      cases p
      exact ⟨rfl,rfl⟩
    exact exactResult read
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,⟨_,_,rfl,rfl,route⟩,by rw [bad];exact .done⟩

/-- The error is materialized once in the arrow's realm. In particular
a mixed-realm chain cannot rewrap the reference error using the realm
of a forwarding site. This also rules out a normal completion. -/
theorem Linked.before_super (link : Linked h opts fn r s (code (Lexical.statement r false)))
    (shape : CallableAudit.Concise s)
    (stored : h.envs s.scope = some (.function e)) (unset : e.thisBinding = .uninitialized)
    {sites : List Site} (links : ∀ b ∈ sites, b.live h) :
    Runs machine h (around ⟨fn,recv,args⟩ sites).invoke f out ↔
      ∃ id it err,
        let m := afterSetup h r fn s args id it
        Lexical.Fresh h id it ∧ m.objects err = none ∧
        f = stacked (m.set err (errorCell (r.errorProto (.native .referenceError)))) h.contexts ∧
        out = .error (.thrown (.object err)) := by
  have ok : Terminal machine h ⟨fn,recv,args⟩ :=
    (link.arrow shape (.receiver r) args).toTerminal
  rw [(ok.agrees links).original,ok.call]
  obtain ⟨_,found,kind,home,_⟩ := link.live
  change Runs _ _ (invoke fn (.call recv args)) _ _ ↔ _
  rw [CallableAudit.invoked shape found kind home link.translated,CallableAudit.ExecutesBody,
    Lexical.finish_return]
  constructor
  · rintro ⟨id,it,m,empty,obj,gen,exec,rfl⟩
    cases out with
    | ok value =>
      have eq := ((unbound shape stored unset empty).mp
        (BufferConstructors.exposed_ok.mp exec)).2
      contradiction
    | error fault =>
      obtain ⟨_,_,read,pub⟩ := CollectionAbrupt.expose_error.mp exec
      obtain ⟨rfl,eq⟩ := (unbound shape stored unset empty).mp read
      cases eq
      obtain ⟨err,free,rfl,rfl⟩ := pub
      exact ⟨id,it,err,⟨empty,obj,gen⟩,free,rfl,rfl⟩
  · rintro ⟨id,it,err,⟨empty,obj,gen⟩,free,rfl,rfl⟩
    refine ⟨id,it,_,empty,obj,gen,CollectionAbrupt.expose_error.mpr
      ⟨_,.fault .referenceError,?_,err,free,rfl,rfl⟩,rfl⟩
    exact (unbound shape stored unset empty).mpr ⟨rfl,rfl⟩

end Ecma262.Runtime.Tail.Resources.Terminals
