module

public import Ecma262.Runtime.DeclarationAudit.Steps

@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {kind : DisposeKind} {v : Value} {obj : ObjectId}
  {env : EnvId} {h final : Heap}

/-- GetMethod on an object, with its own identity as the receiver. -/
def lookup (δ : Dispatch) (obj : ObjectId) (symbol : SymbolId) : Effect (Option ObjectId) :=
  followed (method δ obj (.get (.sym symbol) (.object obj))) fun
    | .null | .undefined => success none
    | .object f => followed (objectSlot f) fun c =>
      if c.callable then success (some f) else failure .typeError
    | _ => failure .typeError

theorem method_lookup (symbol : SymbolId) :
    run δ (getMethod r (.object obj) (.sym symbol)) = lookup δ obj symbol := by
  have get : getV r (.object obj) (.sym symbol) = invoke obj (.get (.sym symbol) (.object obj)) := rfl
  simp only [getMethod,get,Bind.bind,run_bind,run_invoke,lookup]
  congr 1
  funext value
  cases value <;> simp only [pure,run_bind,run_done,run_raise,run_read,run_if]

def findDispose (δ : Dispatch) (r : Realm) (obj : ObjectId) :
    DisposeKind → Effect (Option ObjectId)
  | .sync => lookup δ obj r.disposeSymbol
  | .asyncDispose wrap =>
    followed (lookup δ obj r.asyncDisposeSymbol) fun
      | some f => success (some f)
      | none => followed (lookup δ obj r.disposeSymbol) fun
        | none => success none
        | some f => followed (run δ (wrap f)) fun wrapped => success (some wrapped)

theorem get_dispose :
    run δ (getDisposeMethod r (.object obj) kind) = findDispose δ r obj kind := by
  cases kind with
  | sync => exact method_lookup _
  | asyncDispose wrap =>
    simp only [getDisposeMethod,requireObject,Bind.bind,run_bind,run_done,followed_success,
      findDispose,method_lookup]
    congr 1
    funext found
    cases found
    · simp only [run_bind,method_lookup]
      congr 1
      funext sync
      cases sync <;> simp only [pure,run_bind,run_done]
    · exact run_done _

def marker : DisposableResource := ⟨none,true,none,by simp⟩

/-- This is the declaration case of AddDisposableResource, with no
explicit disposer. An absent async disposer may fall back to a wrapped
sync method. A nullish value instead records the need for an Await. -/
def acquire (δ : Dispatch) (r : Realm) (kind : DisposeKind) :
    Value → Effect (Option DisposableResource)
  | .null | .undefined => success (if kind.isAsync then some marker else none)
  | .object obj =>
    followed (findDispose δ r obj kind) fun
      | none => failure .typeError
      | some fn => success (some ⟨some obj,kind.isAsync,some fn,by simp⟩)
  | _ => failure .typeError

theorem run_acquire :
    run δ (disposableResource r v kind none) = acquire δ r kind v := by
  cases v
  all_goals first | exact run_raise _ | (cases kind <;> exact run_done _) | skip
  case object obj =>
    simp only [disposableResource,reduceCtorEq,or_self,ite_false,Bind.bind,run_bind,get_dispose,
      acquire]
    congr 1
    funext method
    cases method <;> first | exact run_done _ | exact run_raise _

/-- A getter can run arbitrary code before registration. Take the
declarative component from the heap after that lookup, retaining
changes to all unrelated bindings and environment fields. -/
def push (env : EnvId) : Option DisposableResource → Effect Unit
  | none => success ()
  | some resource => fun h final out =>
    ∃ e d wrap, h.envs env = some e ∧ declarativePart e = some (d,wrap) ∧
      final = EnvironmentRecords.store h env
        (wrap {d with resources := d.resources ++ [resource]}) ∧ out = .ok ()

theorem run_resource :
    run δ (addDisposableResource r env v kind) =
      followed (acquire δ r kind v) (push env) := by
  simp only [addDisposableResource,Bind.bind,run_bind,run_acquire]
  congr 1
  funext resource
  cases resource with
  | none => exact run_done _
  | some resource =>
    funext h final out
    apply propext
    simp only [run,push,EnvironmentRecords.read_iff,EnvironmentRecords.required_iff]
    constructor
    · rintro ⟨e,read,⟨d,wrap⟩,part,wrote⟩
      exact ⟨e,d,wrap,read,part,(EnvironmentRecords.write_iff read).mp wrote⟩
    · rintro ⟨e,d,wrap,read,part,wrote⟩
      exact ⟨e,read,(d,wrap),part,(EnvironmentRecords.write_iff read).mpr wrote⟩

theorem resource_abrupt :
    Runs δ h (addDisposableResource r env v kind) final (.error err) ↔
      acquire δ r kind v h final (.error err) := by
  change run δ _ h final _ ↔ _
  rw [run_resource,followed_error]
  refine or_iff_left ?_
  rintro ⟨mid,_|resource,_,failure⟩
  · exact nomatch failure.2
  · obtain ⟨_,_,_,_,_,_,bad⟩ := failure
    contradiction

open EnvironmentRecords in
theorem push_at {c : Container} {d : Declarative} {resource : DisposableResource}
    (record : h.envs env = some (c.embed d)) :
    push env (some resource) h final out ↔
      final = store h env (c.embed {d with resources := d.resources ++ [resource]}) ∧
        out = .ok () := by
  have part : declarativePart (c.embed d) = some (d,c.embed) := by cases c <;> rfl
  simp [push,record,part,and_assoc]

end Ecma262.Runtime.DeclarationAudit
