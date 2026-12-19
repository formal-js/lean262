module

public import Ecma262.Runtime.Tail.Resources.Queries
public import Ecma262.Runtime.EnvironmentRecords
public import Ecma262.Runtime.HostLayer.Rejections.Events

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources
open EnvironmentRecords

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {h f : Heap} {t : ContextStack} {ctx : ExecutionContext}
  {start answer : Option EnvId} {id : EnvId} {out : Outcome Reference}
  {xs : List (EnvId × Environment)} {name : JSString}

/-- Posting a promise job records the very same originating Script or
Module. This checks the observation on an actual heap mutation, including
when the top frame has no origin. -/
theorem Stable.post (job : PromiseJob) (realm : Option Realm) :
    Stable (Program.issue (.enqueuePromise job realm)) := by
  intro δ h f out t agree steps
  cases steps with
  | step cmd tail =>
    cases tail
    obtain ⟨rfl,rfl⟩ := HostLayer.Rejections.witnessed cmd
    refine ⟨rfl,?_⟩
    rw [agree.active]
    exact .step .enqueuePromise .done

theorem Stable.brand (r : Realm) (name : JSString) (v : Value) :
    Stable (privateIn r name (.done (.value v))) :=
  Stable.privateMembership _ _ _ (Stable.done v)

/-- Stack compaction leaves the lexical chain intact, including records
still reachable through closures or lexical functions. -/
theorem lexical_chain (chain : Chain h start xs) (t : ContextStack) :
    Chain {h with contexts := t} start xs := by
  induction chain with
  | root => exact .root
  | scope live _ ih => exact .scope live ih

/-- ResolveBinding with or without an explicit starting environment.
The first lexical match may be uninitialized. Search can end before an
object record even if that record occurs later in the chain. We require
no object-method interception along the actual search prefix. -/
theorem resolve_lexical (current : h.contexts.head? = some ctx)
    (beginAt : (start <|> ctx.lexical) = some id)
    (chain : Chain h (some id) xs)
    (search : firstBinding name xs = some answer) (strict : Bool) :
    Runs δ h (resolveBinding name strict start) f out ↔
      f = h ∧ out = .ok (reference name strict answer) := by
  rw [resolve_iff]
  have pureSearch := first_binding_iff (δ := δ) (r := ctx.realm) (strict := strict)
    (after := f) (out := out) chain search
  rw [identifier_iff] at pureSearch
  constructor
  · rintro ⟨other,j,top,begin',proof⟩
    cases Option.some.inj (top.symm.trans current)
    cases Option.some.inj (begin'.symm.trans beginAt)
    exact pureSearch.mp proof
  · exact fun ok => ⟨ctx,id,current,beginAt,pureSearch.mpr ok⟩

theorem resolve_replay (current : h.contexts.head? = some ctx)
    (beginAt : (start <|> ctx.lexical) = some id)
    (chain : Chain h (some id) xs)
    (search : firstBinding name xs = some answer) (strict : Bool)
    (same : h.contexts.head? = t.head?) :
    Runs δ h (resolveBinding name strict start) f out ↔
      f.contexts = h.contexts ∧
      Runs δ {h with contexts := t} (resolveBinding name strict start) {f with contexts := t} out := by
  rw [resolve_lexical current beginAt chain search,
    resolve_lexical (h := {h with contexts := t}) (same.symm.trans current)
      beginAt (lexical_chain chain t) search]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨eq,e,rfl⟩
    have back := congrArg (fun h' : Heap => {h' with contexts := h.contexts}) e
    change {f with contexts := h.contexts} = h at back
    rw [←eq] at back
    exact ⟨back,rfl⟩

/-- Conditional form of the tail-chain result for lexical resolution.
The chain starts on the heap prior to preparation, using the named lexical
environment of the last callee in the fold. -/
theorem chain_resolution {c x : ExecutionContext} {rest calls : ContextStack}
    (current : h.contexts = c :: rest)
    (beginAt : (start <|>
      ((x :: calls).foldl State.replace ⟨c,getActiveScriptOrModule rest⟩).running.lexical) = some id)
    (path : Chain h (some id) xs) (search : firstBinding name xs = some answer) (strict : Bool) :
    Runs δ h (chain (resolveBinding name strict start) (x :: calls)) f out ↔
      f = {h with contexts := releaseTop h.contexts} ∧ out = .ok (reference name strict answer) := by
  have top := (compact c rest (x :: calls)).1
  rw [chain_iff current]
  simp only [resolve_lexical (h := {h with contexts := logical c rest (x :: calls)})
    top beginAt (lexical_chain path _) search]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.Tail.Resources
