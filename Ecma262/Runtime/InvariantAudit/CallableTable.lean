module

public import Ecma262.Runtime.InvariantAudit.Histories

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {sort : Option Sort.Policy}
  {s : FunctionSlots} {h f : Heap} {fn : ObjectId} {c : Cell} {m : Method α}

/-- Conditions on the slots, independent of the surrounding heap or
the input list. Call and Construct use the same source compiler. -/
def Ready (opts : ScriptSyntax.Options) (c : Cell) (s : FunctionSlots) : Prop :=
  ∃ home code, c.realm = some home ∧ compileFunction home s opts = .ok code

abbrev engine (r : Realm) (opts : ScriptSyntax.Options) (host : Host) (sort : Option Sort.Policy) :=
  ecmaDispatch r opts host sort

def caller (r : Realm) (stack : ContextStack) :=
  (stack.head?.map ExecutionContext.realm).getD r

theorem call_dispatch (kind : c.flavor = .function s) (atHome : c.realm = some home)
    (compiled : compileFunction home s opts = .ok code) (stack : ContextStack)
    (recv : Value) (args : List Value) :
    (engine r opts host sort).body stack fn c (.call recv args) =
      some (ordinaryCall home fn s code recv args) := by
  simp [engine,ecmaDispatch,kind,functionBody,atHome,compiled,Except.toOption]

theorem construct_dispatch (kind : c.flavor = .function s) (yes : c.constructor = true)
    (atHome : c.realm = some home) (compiled : compileFunction home s opts = .ok code)
    (stack : ContextStack) (args : List Value) (target : ObjectId) :
    (engine r opts host sort).body stack fn c (.construct args target) =
      some (ordinaryConstruct (caller r stack) home fn s c.constructorKind code args target) := by
  simp [engine,ecmaDispatch,kind,functionBody,yes,atHome,compiled,Except.toOption,caller]

/-- A function marked callable cannot satisfy MethodTable with a
missing realm or a compiler diagnostic. This implication does not
assume a call terminates or a fresh environment exists. -/
theorem necessary (kind : c.flavor = .function s) (active : c.callable = true)
    (table : MethodTable r opts (engine r opts host sort) h fn c (fun _ => False)) :
    Ready opts c s := by
  obtain ⟨prog,body,_⟩ := table.present (.call .undefined []) active
  simp only [engine,ecmaDispatch,kind,functionBody] at body
  cases realm : c.realm with
  | none => simp [realm] at body
  | some a =>
    cases result : compileFunction a s opts with
    | error => simp [realm,result,Except.toOption] at body
    | ok code => exact ⟨_,_,realm,result⟩

def Common {β : Type} : Method β → Prop
  | .call .. | .construct .. => False
  | _ => True

inductive Kind (opts : ScriptSyntax.Options) (c : Cell) : Prop where
  | plain (ok : Plain c)
  | function {s : FunctionSlots} (type : c.flavor = .function s)
      (yes : c.callable = true) (ready : Ready opts c s)

theorem Kind.calls (k : Kind opts c) : c.constructor = true → c.callable = true := by
  cases k with
  | plain ok => simp [ok.noConstruct]
  | function _ yes _ => exact fun _ => yes

theorem Kind.common (k : Kind opts c) (shared : Common m) (stack : ContextStack) :
    (engine r opts host sort).body stack fn c m = ordinaryBody fn c m := by
  cases k with
  | plain ok => exact ecma _ _ _ _ _ _ _ ok _
  | function eq _ _ =>
    cases m <;> first | contradiction | simp only [engine,ecmaDispatch,eq,functionBody]

theorem table (found : h.objects fn = some c) (k : Kind opts c) :
    MethodTable r opts (engine r opts host sort) h fn c (fun _ => False) := by
  cases k with
  | plain ok => exact InvariantAudit.table (ecma _ _ _ _) _ _ found ok
  | @function slots kind active ready =>
    obtain ⟨home,code,realm,compiled⟩ := ready
    refine ⟨found,fun _ => active,?_⟩
    intro α m has
    have same : family c = .ecmaFunction := by simp [family,kind]
    have defined : ∃ p, (engine r opts host sort).body h.contexts fn c m = some p := by
      cases m with
      | call => exact ⟨_,call_dispatch kind realm compiled _ _ _⟩
      | construct => exact ⟨_,construct_dispatch kind has realm compiled _ _ _⟩
      | _ => simp only [engine,ecmaDispatch,kind,functionBody,ordinaryBody]; exact ⟨_,rfl⟩
    obtain ⟨p,body⟩ := defined
    refine ⟨p,body,False.elim,fun _ => ?_⟩
    unfold prescribed
    rw [same]
    cases m with
    | call | construct => exact ⟨p,body,fun _ _ => Iff.rfl⟩
    | _ =>
      simp only [engine,ecmaDispatch,kind,functionBody] at body
      refine ⟨p,?_,fun _ _ => Iff.rfl⟩
      first | exact body | simpa only [ordinaryReference,kind] using body

theorem table_iff (found : h.objects fn = some c) (kind : c.flavor = .function s)
    (active : c.callable = true) :
    MethodTable r opts (engine r opts host sort) h fn c (fun _ => False) ↔
      Ready opts c s :=
  ⟨necessary kind active,fun ready => table found (.function kind active ready)⟩

end Ecma262.Runtime.InvariantAudit.Callable
