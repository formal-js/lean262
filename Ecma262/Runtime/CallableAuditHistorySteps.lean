module

public import Ecma262.Runtime.CallableAuditHistoryPlan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

variable {m : Method α} {origin : Heap}

/-- Restrictions on the requested methods. The prototype routes and
the callbacks are checked in the original heap alone. No intermediate
state, outcome, or effect certificate is required. -/
inductive Supported (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (origin : Heap)
    (i : ObjectId) : {α : Type} → Method α → Prop where
  | proto : Supported opts P origin i .getProto
  | extensible : Supported opts P origin i .extensible
  | prevent : Supported opts P origin i .prevent
  | own (k : Key) : Supported opts P origin i (.own k)
  | keys : Supported opts P origin i .ownKeys
  | define (k : Key) (v : Value) (w e b : Option Bool) :
      Supported opts P origin i (.defineOwn k ⟨.data (some v) w,e,b⟩)
  | delete (k : Key) : Supported opts P origin i (.delete k)
  | has {need allowed} (chain : Chain opts origin need allowed i) (key : Key) :
      Supported opts P origin i (.has key)
  | get {need key} (chain : Chain opts origin need (Plan opts origin) i) (yes : need (.read key))
      (recv : Value) : Supported opts P origin i (.get key recv)
  | set {need key j} (chain : Chain opts origin need (Plan opts origin) i) (yes : need (.write key))
      (receiver : P j) (v : Value) : Supported opts P origin i (.set key v (.object j))

def Inputs (opts : ScriptSyntax.Options) (P : ObjectId → Prop) (origin : Heap) : Observation → Prop
  | .answer i m _ => P i ∧ Supported opts P origin i m

private theorem basic (mem : P i) (shared : Callable.Common m) (lookup : Lookup δ h i m) :
    CallableAudit.Scope P r δ ⟨h,f,.answer i m ans⟩ :=
  .inl ⟨mem,lookup,fun bad => (bad shared).elim⟩

private theorem present (previous : Move origin h)
    (targets : Targets opts P origin) (mem : P i) : ∃ u, OrdinaryAt D h i u := by
  obtain ⟨u,live,kind,_⟩ := previous.change.targets targets _ mem
  exact ⟨_,.of_kind live kind⟩

theorem Supported.safe (initial : Targets opts P origin) (mem : P i) (previous : Move origin h)
    (ok : Supported opts P origin i m) :
    Safe D h (invoke i m) ∧ CallableAudit.Scope P r D ⟨h,f,.answer i m ans⟩ := by
  obtain ⟨u,atI⟩ := present (r := r) (host := host) (policy := policy) previous initial mem
  have calls : ∀ fn, Plan opts origin fn → Invocable D h fn :=
    fun _ pl => pl.sound _ previous
  cases ok with
  | proto => exact ⟨.exactly atI.parent (.refl _),basic mem True.intro True.intro⟩
  | extensible =>
    refine ⟨?_,basic mem True.intro True.intro⟩
    intro f ans run
    rw [StringInstances.invoke_iff atI.live (p := .done u.base.extensible)
      (atI.methods .extensible True.intro)] at run
    exact Safe.pure _ _ _ run
  | prevent =>
    refine ⟨?_,basic mem True.intro True.intro⟩
    intro f ans run
    rw [StringInstances.invoke_iff atI.live (p := saveChange i u (true,u.base.preventExtensions))
      (atI.methods .prevent True.intro)] at run
    obtain ⟨rfl,rfl⟩ := (commit atI.live _ _ _).mp run
    exact ⟨saved_stack (.saved atI.live (.update atI.live (preserves_prevent _) (fun ok => ok))
      ⟨rfl,fun _ _ _ _ _ hit => hit⟩),True.intro⟩
  | own k => exact ⟨.exactly (atI.own k) (.refl _),basic mem True.intro True.intro⟩
  | keys =>
    refine ⟨?_,basic mem True.intro True.intro⟩
    intro f ans run
    rw [StringInstances.invoke_iff atI.live (p := .done u.base.ownPropertyKeys)
      (atI.methods .ownKeys True.intro)] at run
    exact Safe.pure _ _ _ run
  | define k v w e b => exact ⟨.data atI k v w e b,basic mem True.intro True.intro⟩
  | delete _ => exact ⟨.erase atI,basic mem True.intro True.intro⟩
  | has chain key =>
    obtain ⟨_,path,_⟩ := (chain.later previous).find (r := r) (host := host) (policy := policy) key
    exact ⟨.exactly path.has (.refl _),basic mem True.intro ⟨_,path⟩⟩
  | @get need key chain yes recv =>
    have now := chain.later previous
    refine ⟨now.read calls yes recv,?_⟩
    obtain ⟨result,path,sel⟩ := now.find (r := r) (host := host) (policy := policy) key
    by_cases clear : readable result
    · exact basic mem True.intro ⟨_,path,clear⟩
    rcases result with _|⟨⟨_,_⟩|⟨_|fn,_⟩,_,_⟩ <;> try exact (clear True.intro).elim
    exact .inr ⟨mem,.read path (calls fn (sel.1 fn yes rfl)).callback⟩
  | @set need key j chain yes receiver val =>
    have now := chain.later previous
    obtain ⟨_,atJ⟩ := present (r := r) (host := host) (policy := policy) previous initial receiver
    refine ⟨now.write calls yes val atJ,?_⟩
    obtain ⟨result,path,sel⟩ := now.find (r := r) (host := host) (policy := policy) key
    by_cases clear : writableHere result
    · exact basic mem True.intro ⟨⟨_,atJ⟩,_,path,clear⟩
    rcases result with _|⟨⟨_,_⟩|⟨_,_|fn⟩,_,_⟩ <;> try exact (clear True.intro).elim
    exact .inr ⟨mem,.write path (calls fn (sel.2 fn yes rfl)).callback⟩

end Ecma262.Runtime.CallableAudit.Nested
