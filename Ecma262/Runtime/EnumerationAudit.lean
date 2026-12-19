module

public import Ecma262.Runtime.EnumerationAudit.Trace
public import Ecma262.Runtime.Builtins

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration

theorem runtime_results (r : Realm) (host : Host) (sort : Option Sort.Policy)
    (opts : ScriptSyntax.Options) :
    ResultMethods (runtimeDispatch r host sort opts) := fun _ _ _ _ _ => rfl

variable {δ : Dispatch} {r : Realm} {h final : Heap} {id obj : ObjectId}
    {c : Cell} {f g : Frontier}

/-- Once the implementation has entered buffered mode, observation of
the actual, unrestricted dispatch is equivalent to the specification
step. This direction does not assume that the next policy has a plan. -/
theorem parked_reply_iff (ordinary : ResultMethods δ)
    (found : h.objects id = some c) (active : c.forInIterator = some (parked f))
    (vary : h.enumerations id = some .varying) :
    (Runs δ h (dispatch r (.object id)) final (.ok (.object obj)) ∧
      Observed r id final g result obj) ↔ SpecReply r δ id h f final g result obj := by
  have current : Active h id f := ⟨vary,c,parked f,found,active,rfl⟩
  constructor
  · rintro ⟨run,observed⟩
    have outcome := (parked_iff found active vary).mp run
    obtain ⟨plan,ok⟩ := (buffered_iff found active).mpr outcome
    exact (planned_iff ordinary current).mp ⟨⟨{plan := some plan},rfl,ok⟩,observed⟩
  · intro step
    exact ⟨((planned_iff ordinary current).mpr step).dispatch current,step.observed⟩

/-- Once a processed key is ready, no later choice can report end of
iteration until that key is returned. -/
theorem no_early_done (ordinary : ResultMethods δ)
    (found : h.objects id = some c) (active : c.forInIterator = some (parked f))
    (vary : h.enumerations id = some .varying) (waiting : k ∈ f.ready)
    (run : Runs δ h (dispatch r (.object id)) final (.ok (.object obj))) :
    ¬Observed r id final g none obj := by
  intro observed
  obtain ⟨_,_,answer,_⟩ := (parked_reply_iff ordinary found active vary).mp ⟨run,observed⟩
  rw [answer.exhausted.1] at waiting
  contradiction

/-- The unfiltered next-method transition, observing the resulting
private queue and the actual iterator-result object. -/
def Dispatched (r : Realm) (δ : Dispatch) (id : ObjectId) : Reply :=
  fun h _ final g result obj =>
    Runs δ h (dispatch r (.object id)) final (.ok (.object obj)) ∧
      Observed r id final g result obj

theorem Trace.dispatch (trace : Trace δ id (Planned r δ id) body h f names final g) :
    Trace δ id (Dispatched r δ id) body h f names final g :=
  trace.map (fun active step => ⟨step.dispatch active,step.2⟩)

/-- A finite sequence of actual buffered policy choices corresponds to
a finite sequence of answers, including all intervening loop-body effects. -/
theorem runtime_trace_iff (initial : Realm) (host : Host) (sort : Option Sort.Policy)
    (opts : ScriptSyntax.Options) :
    let methods := runtimeDispatch initial host sort opts
    Trace methods id (Planned r methods id) body h f names final g ↔
      Trace methods id (SpecReply r methods id) body h f names final g :=
  trace_iff (runtime_results initial host sort opts)

end Ecma262.Runtime.Enumeration
