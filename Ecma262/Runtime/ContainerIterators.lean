module

public import Ecma262.Runtime.ContainerIterators.Errors
public import Ecma262.Runtime.ContainerIterators.Mutation

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators.Mode
open Collections
open Enumeration (hasDone)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def atCursor (q : Mode α) (r : Realm) (h : Heap) (o g : ObjectId) : Cursor → Prop
  | .active i => q.Active r h o g i
  | .finished => q.Finished r h g

/-- A completed iterator has no remaining dependency on the collection.
An active one is evaluated against the entries present at this call. -/
def source (q : Mode α) (h : Heap) (o : ObjectId) (xs : Entries α) : Cursor → Prop
  | .active _ => ∃ c, h.objects o = some c ∧ q.slot c = some xs
  | .finished => True

def reported (origin resumer : Realm) (f : Heap) (id pairId : ObjectId) : Option Yield → Prop
  | none => f.objects id = some (hasDone resumer .undefined true)
  | some y => f.objects id = some (hasDone origin (value pairId y) false) ∧
    Representation origin f pairId y

variable {q : Mode α} {h : Heap} {o g fn id pairId : ObjectId}
  {xs : Entries α} {current : Cursor} {r caller owner : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- Every cursor state admits a concrete call to the installed next
method. All modes use the common cursor, identified with mapNext and
setNext by map_observed and set_observed. The pair address is used
only for entries, and its freshness is required only in that branch. -/
theorem public_step (method : Installed h fn owner q.successor)
    (position : q.atCursor r h o g current) (contents : q.source h o xs current)
    (free : h.objects id = none)
    (room : ∀ a b, (q.observed xs current).1 = some (.array a b) →
      h.objects pairId = none ∧ id ≠ pairId) (args : List Value) :
    let step := q.observed xs current
    ∃ f, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      f (.ok (.object id)) ∧ q.atCursor r f o g step.2 ∧ reported r owner f id pairId step.1 ∧
      Unchanged h f g ∧ f.contexts = h.contexts := by
  cases current with
  | finished =>
    obtain ⟨run,done,tag⟩ := again (caller := caller) (opts := opts) (host := host)
      (policy := policy) method position free args
    exact ⟨_,run,done,tag,fun _ _ _ present => published free present _ _ _,rfl⟩
  | active i =>
    obtain ⟨c,live,data⟩ := contents
    have form : Collections.next xs (.active i) = (none,.finished) ∨
        ∃ k v j, Collections.next xs (.active i) = (some (k,v),.active j) := by
      rw [Collections.next,cursor]
      split
      · exact .inl rfl
      · exact .inr ⟨_,_,_,rfl⟩
    rcases form with stop|⟨k,v,j,hit⟩
    · obtain ⟨run,done,tag,other⟩ := finish (caller := caller) (opts := opts) (host := host)
        (policy := policy) method position live data stop free args
      simp only [observed,stop]
      exact ⟨_,run,done,tag,other,rfl⟩
    · simp only [observed,hit,Option.map_some,Option.some.injEq] at room ⊢
      have ample : Available h id pairId (q.item k v) := by
        refine ⟨free,?_,fun a b eq => (room a b eq).2⟩
        cases e : q.item k v with
        | item => trivial
        | array a b => exact (room a b e).1
      obtain ⟨_,run,more,tag,pair,other,stack,_⟩ := advance (caller := caller) (opts := opts)
        (host := host) (policy := policy) method position live data hit ample args
      exact ⟨_,run,more,⟨tag,pair⟩,other,stack⟩

end Ecma262.Runtime.ContainerIterators.Mode
