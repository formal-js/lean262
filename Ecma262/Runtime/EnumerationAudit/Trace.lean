module

public import Ecma262.Runtime.EnumerationAudit.Safety

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- At a buffered call boundary the private slot supplies the frontier.
This permits both initial entry from a released reference iterator and
resumption after arbitrary intervening user code. -/
def Active (h : Heap) (id : ObjectId) (f : Frontier) : Prop :=
  h.enumerations id = some .varying ∧
    ∃ c state, h.objects id = some c ∧ c.forInIterator = some state ∧ resumeFrontier state = f

abbrev Reply := Heap → Frontier → Heap → Frontier → Option JSString → ObjectId → Prop

/-- The specification observation and the subsequent private iterator
write and fresh result allocation. -/
def SpecReply (r : Realm) (δ : Dispatch) (id : ObjectId) : Reply :=
  fun h f final g result obj =>
    ∃ mid cell, Answer δ h f mid g result ∧ mid.objects id = some cell ∧
      mid.objects obj = none ∧ final = deliver r mid id cell g result obj

/-- Read the two resulting objects from the final heap. The private
slot determines the next state, not a plan supplied by the caller. -/
def Observed (r : Realm) (id : ObjectId) (final : Heap) (g : Frontier)
    (result : Option JSString) (obj : ObjectId) : Prop :=
  (∃ c, final.objects id = some c ∧ c.forInIterator = some (parked g)) ∧
  final.objects obj = some (hasDone r ((result.map Value.string).getD .undefined) result.isNone)

/-- The runtime chooses a buffered policy through the same command as
all other enumeration policies. -/
def Planned (r : Realm) (δ : Dispatch) (id : ObjectId) : Reply :=
  fun h _ final g result obj =>
    (∃ p : Policy, p.plan.isSome = true ∧
      Runs δ h (next r (.object id) (select .varying (some p))) final (.ok (.object obj))) ∧
    Observed r id final g result obj

section Single
variable {r : Realm} {δ : Dispatch} {h mid final : Heap} {f g : Frontier} {id obj : ObjectId}

theorem hasDone_injective {x y : Option JSString}
    (eq : hasDone r ((x.map Value.string).getD .undefined) x.isNone =
      hasDone r ((y.map Value.string).getD .undefined) y.isNone) : x = y := by
  let field (cell : Cell) := cell.base.own (key "value")
  have value (v : Value) (done : Bool) :
      field (hasDone r v done) = some ⟨.data v true,true,true⟩ := rfl
  have same := congrArg field eq
  rw [value,value] at same
  cases x <;> cases y <;> simp at same ⊢ <;> exact same

theorem SpecReply.observed (step : SpecReply r δ id h f final g result obj) :
    Observed r id final g result obj := by
  obtain ⟨_,_,_,found,free,rfl⟩ := step
  have ne : id ≠ obj := by rintro rfl; rw [found] at free; contradiction
  exact ⟨⟨_,deliver_parked ne,rfl⟩,deliver_result⟩

theorem Observed.unique (a : Observed r id final g result obj)
    (b : Observed r id final g' result' obj) : g = g' ∧ result = result' := by
  obtain ⟨⟨_,left,stored⟩,x⟩ := a
  obtain ⟨⟨_,right,saved⟩,y⟩ := b
  cases Option.some.inj (left.symm.trans right)
  have eq := Option.some.inj (stored.symm.trans saved)
  exact ⟨Option.some.inj (congrArg ForInIterator.buffered eq),
    hasDone_injective (Option.some.inj (x.symm.trans y))⟩

theorem planned_iff (ordinary : ResultMethods δ) (active : Active h id f) :
    Planned r δ id h f final g result obj ↔ SpecReply r δ id h f final g result obj := by
  obtain ⟨_,_,state,found,slot,rfl⟩ := active
  constructor
  · rintro ⟨⟨p,choice,run⟩,observed⟩
    obtain ⟨plan,choice⟩ := Option.isSome_iff_exists.mp choice
    have ok := (buffered_iff found slot).mp
      ⟨plan,by rw [← chosen choice]; exact run⟩
    obtain ⟨mid,g',result',cell,obj',answer,live,free,published,eq⟩ := (buffered_ok ordinary).mp ok
    cases eq
    have step : SpecReply r δ id h (resumeFrontier state) final g' result' _ :=
      ⟨_,_,answer,live,free,published⟩
    obtain ⟨rfl,rfl⟩ := observed.unique step.observed
    exact step
  · intro step
    refine ⟨?_,step.observed⟩
    obtain ⟨_,_,answer,live,free,published⟩ := step
    have ok : Buffered r δ id h (resumeFrontier state) final (.ok (.object obj)) :=
      (buffered_ok ordinary).mpr ⟨_,_,_,_,_,answer,live,free,published,rfl⟩
    obtain ⟨plan,run⟩ := (buffered_iff found slot).mpr ok
    exact ⟨{plan := some plan},rfl,run⟩

theorem Planned.dispatch (active : Active h id f)
    (step : Planned r δ id h f final g result obj) :
    Runs δ h (Enumeration.dispatch r (.object id)) final (.ok (.object obj)) := by
  obtain ⟨⟨p,_,run⟩,_⟩ := step
  exact (dispatch_iff _ _ _ _ _ _ _ active.1).mpr ⟨some p,run⟩

end Single

/-- A full finite enumeration. The loop body can perform arbitrary
effects between calls. The private frontier persists to the next call. -/
inductive Trace (δ : Dispatch) (id : ObjectId) (reply : Reply) (body : JSString → Program Unit) :
    Heap → Frontier → List JSString → Heap → Frontier → Prop where
  | done (active : Active h id f) (last : reply h f final g none obj) :
      Trace δ id reply body h f [] final g
  | yield (active : Active h id f) (step : reply h f mid g (some k) obj)
      (effects : Runs δ mid (body k) resumed (.ok ()))
      (later : Trace δ id reply body resumed g rest final last) :
      Trace δ id reply body h f (k :: rest) final last

variable {r : Realm} {δ : Dispatch} {h mid final : Heap} {f g : Frontier} {id obj : ObjectId}

theorem Trace.map {before after : Reply}
    (project : ∀ {h f mid g result obj}, Active h id f →
      before h f mid g result obj → after h f mid g result obj)
    (trace : Trace δ id before body h f names final g) :
    Trace δ id after body h f names final g := by
  induction trace with
  | done active last => exact .done active (project active last)
  | yield active step effects _ ih => exact .yield active (project active step) effects ih

theorem trace_iff (ordinary : ResultMethods δ) :
    Trace δ id (Planned r δ id) body h f names final g ↔
      Trace δ id (SpecReply r δ id) body h f names final g :=
  ⟨Trace.map (fun active => (planned_iff ordinary active).mp),
   Trace.map (fun active => (planned_iff ordinary active).mpr)⟩

theorem Trace.complete (trace : Trace δ id (SpecReply r δ id) body h f names final g) :
    g.delivered = names.reverse ++ f.delivered ∧ g.ready = [] ∧ g.current = none ∧
    g.unprocessed = none ∧ (∀ k ∈ f.ready, k ∈ names) ∧ (f.Safe → g.Safe) := by
  induction trace with
  | done _ last =>
    obtain ⟨_,_,answer,_⟩ := last
    obtain ⟨empty,pending,endChain,finished⟩ := answer.exhausted
    exact ⟨answer.history,pending,endChain,finished,by simp [empty],answer.preserves⟩
  | yield _ step _ _ ih =>
    obtain ⟨_,_,answer,_⟩ := step
    obtain ⟨history,queue,atEnd,finished,kept,safe⟩ := ih
    refine ⟨?_,queue,atEnd,finished,?_,fun ok => safe (answer.preserves ok)⟩
    · rw [history,answer.history,List.reverse_cons,List.append_assoc]; rfl
    · intro k waiting
      rcases answer.retains waiting with hit|pending
      · cases hit; exact .head _
      · exact .tail _ (kept k pending)

theorem Trace.guarantees (ordinary : ResultMethods δ) (safe : f.Safe)
    (trace : Trace δ id (Planned r δ id) body h f names final g) :
    names.Nodup ∧ (∀ k ∈ f.ready, k ∈ names) ∧ g.ready = [] ∧
      g.current = none ∧ g.unprocessed = none := by
  obtain ⟨history,empty,atEnd,finished,kept,valid⟩ := ((trace_iff ordinary).mp trace).complete
  have unique := (valid safe).1
  rw [empty,history,List.nil_append] at unique
  exact ⟨(List.reverse_perm _).nodup (List.nodup_append.mp unique).1,kept,empty,atEnd,finished⟩

end Ecma262.Runtime.Enumeration
