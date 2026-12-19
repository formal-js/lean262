module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Permutation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- Interpretation of an iterator slot at a call boundary. A switch
to buffering can omit the earlier delivery log, never the visited set. -/
inductive Represents (f : Frontier) : ForInIterator → Prop
  | immediate (fit : Tracks f s) : Represents f s
  | buffered (same : Equivalent stored f) : Represents f (parked stored)

/-- The full observable answer on the actual heap, with the private
cursor change made explicit. For abrupt outcomes the immediate algorithm
may already have performed private writes before a method threw. -/
inductive Simulation (r : Realm) (δ : Dispatch) (id : ObjectId) (h : Heap) (f : Frontier) :
    Heap → Outcome Value → Prop
  | reply (answer : Answer δ h f model g result)
      (cursor : Holds model id s actual) (fit : Represents g s) (available : actual.objects obj = none) :
      Simulation r δ id h f
        (publish r actual obj ((result.map Value.string).getD .undefined) result.isNone)
        (.ok (.object obj))
  | fail (answer : Interrupted δ h f model err)
      (cursor : final = model ∨ ∃ s, Holds model id s final) :
      Simulation r δ id h f final (.error err)

variable {δ : Dispatch} {r : Realm} {id obj : ObjectId} {h final : Heap}
    {f : Frontier} {state : ForInIterator} {cell : Cell}

theorem Represents.equivalent (fit : Represents f state) :
    Equivalent (resumeFrontier state) f := by
  cases fit with
  | immediate same => exact same.equivalent
  | buffered same => exact same

theorem immediate_sound (ordinary : ResultMethods δ)
    (found : h.objects id = some cell) (slot : cell.forInIterator = some state)
    (fit : Represents f state) (privateCalls : Tracks f state → PrivateFrom δ id h f)
    (run : Immediate r δ id h final out) : Simulation r δ id h f final out := by
  cases fit with
  | buffered => exact False.elim (no_immediate found slot run)
  | immediate tracked =>
    cases sound ordinary (privateCalls tracked) (Holds.start found slot) tracked run with
    | normal answer cursor matching free => exact .reply answer cursor (.immediate matching) free
    | abrupt failed cursor => exact .fail failed (.inr ⟨_,cursor⟩)

theorem buffered_sound (ordinary : ResultMethods δ) (fit : Represents f state)
    (run : Buffered r δ id h (resumeFrontier state) final out) :
    Simulation r δ id h f final out := by
  cases out with
  | ok value =>
    obtain ⟨mid,g,result,c,obj,answer,live,free,rfl,rfl⟩ := (buffered_ok ordinary).mp run
    obtain ⟨_,step,same⟩ := fit.equivalent.answer answer
    have cursor : Holds mid id (parked g) (mid.set id {c with forInIterator := some (parked g)}) :=
      ⟨c,live,set_cursor live _⟩
    have different : obj ≠ id := by rintro rfl; rw [live] at free; contradiction
    exact .reply step cursor (.buffered same)
      (by rw [Heap.get_other _ _ _ _ different]; exact free)
  | error err =>
    exact .fail (fit.equivalent.interrupted ((buffered_error ordinary).mp run)) (.inl rfl)

/-- Every dispatch, including the reference path under a live watch,
a relaxed immediate policy, a switch to buffering, or a further buffered
reply, respects the same frontier semantics. The private-call premise
is only needed while the immediate iterator is still active. -/
theorem dispatch_sound (ordinary : ResultMethods δ) (found : h.objects id = some cell)
    (slot : cell.forInIterator = some state) (fit : Represents f state)
    (privateCalls : Tracks f state → PrivateFrom δ id h f)
    (run : Runs δ h (dispatch r (.object id)) final out) : Simulation r δ id h f final out := by
  have guarded : ∃ guard, h.enumerations id = some guard := by
    cases run with
    | step cmd tail =>
      have evidence : ∀ {α : Type} {op : Command α} {mid result}, Executes δ h op mid result →
          (match op with
          | .enumerationChoice i => ∃ guard, h.enumerations i = some guard
          | _ => True) := by
        intro _ _ _ _ executed
        cases executed <;> try exact True.intro
        case enumerationChoice known => exact ⟨_,known⟩
      exact evidence cmd
  obtain ⟨guard,known⟩ := guarded
  cases guard with
  | watch root ancestors =>
    have mandatory := (watched_iff _ _ _ _ _ _ _ _).mp
      ((dispatch_iff _ _ _ _ _ _ _ known).mp run)
    exact immediate_sound ordinary found slot fit privateCalls (.inl mandatory)
  | varying =>
    rcases (varying_iff found slot known).mp run with immediate|buffered
    · exact immediate_sound ordinary found slot fit privateCalls immediate
    · exact buffered_sound ordinary fit buffered

theorem runtime_ordinary (initial : Realm) (host : Host) (sort : Option Sort.Policy)
    (opts : ScriptSyntax.Options) (found : h.objects id = some cell)
    (slot : cell.forInIterator = some state) (fit : Represents f state)
    (chain : OrdinaryChain h f.current)
    (run : Runs (runtimeDispatch initial host sort opts) h (dispatch r (.object id)) final out) :
    Simulation r (runtimeDispatch initial host sort opts) id h f final out := by
  apply dispatch_sound (runtime_results initial host sort opts) found slot fit _ run
  exact fun _ => chain.privateFrom (runtime_plain initial host sort opts)

theorem basic_all (found : h.objects id = some cell) (slot : cell.forInIterator = some state)
    (fit : Represents f state) (run : Runs basic h (dispatch r (.object id)) final out) :
    Simulation r basic id h f final out :=
  dispatch_sound basic_results found slot fit (fun _ => PrivateCalls.localize (basic_private id)) run

/-- Recover the actual returned name and the new live iterator slot.
The same logical frontier can be reused at the next iteration, with
the delivery history intact regardless of the chosen private mode. -/
theorem Simulation.returned (sim : Simulation r δ id h f final (.ok value)) :
    ∃ model g result obj s c,
      Answer δ h f model g result ∧ value = .object obj ∧
      final.objects obj = some (hasDone r ((result.map Value.string).getD .undefined) result.isNone) ∧
      final.objects id = some c ∧ c.forInIterator = some s ∧ Represents g s := by
  cases sim with
  | @reply model g result s actual obj answer cursor fit free =>
    obtain ⟨c,live,slot⟩ := cursor.slot
    have other : id ≠ obj := by rintro rfl; rw [live] at free; contradiction
    exact ⟨model,g,result,obj,s,c,answer,rfl,Heap.get_set _ _ _,
      by simp only [publish,Heap.get_other _ _ _ _ other,live],slot,fit⟩

theorem Simulation.observed (sim : Simulation r δ id h f final (.ok (.object obj)))
    (returned : final.objects obj =
      some (hasDone r ((result.map Value.string).getD .undefined) result.isNone)) :
    ∃ model g s c, Answer δ h f model g result ∧
      final.objects id = some c ∧ c.forInIterator = some s ∧ Represents g s := by
  obtain ⟨_,_,_,_,_,_,answer,eq,appears,live,slot,fit⟩ := sim.returned
  cases eq
  cases Ecma262.Runtime.Enumeration.hasDone_injective (Option.some.inj (returned.symm.trans appears))
  exact ⟨_,_,_,_,answer,live,slot,fit⟩

end Ecma262.Runtime.Enumeration.Immediate

namespace Ecma262.Runtime.Enumeration.Immediate

/-- The per-call premise may be verified on a class of states, such
as ordinary prototype chains. Buffered calls need no private-method
premise at all. -/
def Supported (δ : Dispatch) (id : ObjectId) (h : Heap) : Prop :=
  ∀ {cell s f}, h.objects id = some cell → cell.forInIterator = some s →
    Tracks f s → PrivateFrom δ id h f

/-- The externally recorded sequence of complete next calls. Between
calls the loop body can mutate its target freely. It cannot overwrite
the inaccessible iterator's private slots. No constraint on the chosen
policies is imposed by these constructors. -/
inductive Calls (r : Realm) (δ : Dispatch) (id : ObjectId)
    (body : JSString → Program Unit) : Heap → List JSString → Heap → Prop
  | done (access : Supported δ id h) (run : Runs δ h (dispatch r (.object id)) final (.ok (.object obj)))
      (returned : final.objects obj = some (hasDone r .undefined true)) :
      Calls r δ id body h [] final
  | yield (access : Supported δ id h) (run : Runs δ h (dispatch r (.object id)) mid (.ok (.object obj)))
      (returned : mid.objects obj = some (hasDone r (.string k) false))
      (effects : Runs δ mid (body k) resumed (.ok ()))
      (hidden : ∀ c s, mid.objects id = some c → c.forInIterator = some s →
        ∃ c', resumed.objects id = some c' ∧ c'.forInIterator = some s)
      (later : Calls r δ id body resumed rest final) :
      Calls r δ id body h (k :: rest) final

variable {r : Realm} {δ : Dispatch} {id : ObjectId} {h final : Heap}
    {f : Frontier} {state : ForInIterator} {cell : Cell}

theorem Calls.history (calls : Calls r δ id body h names final) (ordinary : ResultMethods δ)
    (found : h.objects id = some cell)
    (slot : cell.forInIterator = some state) (fit : Represents f state) (safe : f.Safe) :
    ∃ g : Frontier, g.delivered = names.reverse ++ f.delivered ∧ g.Safe ∧
      g.current = none ∧ g.unprocessed = none ∧ g.ready = [] ∧ ∀ k ∈ f.ready, k ∈ names := by
  induction calls generalizing cell state f with
  | done access run returned =>
    have sim := dispatch_sound ordinary found slot fit (access found slot) run
    obtain ⟨_,g,_,_,answer,_⟩ := sim.observed (result := none) returned
    have done := answer.exhausted
    exact ⟨g,answer.history,answer.preserves safe,done.2.2.1,done.2.2.2,done.2.1,by simp [done.1]⟩
  | yield here run returned _ hidden later ih =>
    have sim := dispatch_sound ordinary found slot fit (here found slot) run
    obtain ⟨_,_,_,_,answer,live,stored,matching⟩ := sim.observed (result := some _) returned
    obtain ⟨c,current,still⟩ := hidden _ _ live stored
    obtain ⟨g,history,valid,atEnd,empty,complete,kept⟩ :=
      ih current still matching (answer.preserves safe)
    refine ⟨g,?_,valid,atEnd,empty,complete,?_⟩
    · rw [history,answer.history,List.reverse_cons,List.append_assoc]; rfl
    · intro k waiting
      rcases answer.retains waiting with hit|pending
      · cases hit; exact .head _
      · exact .tail _ (kept k pending)

theorem Calls.no_duplicate (calls : Calls r δ id body h names final) (ordinary : ResultMethods δ)
    (found : h.objects id = some cell)
    (slot : cell.forInIterator = some state) (fit : Represents f state) (safe : f.Safe) :
    names.Nodup ∧ (∀ k ∈ f.ready, k ∈ names) ∧ ∀ k ∈ names, k ∉ f.delivered := by
  obtain ⟨g,history,valid,_,_,empty,kept⟩ := calls.history ordinary found slot fit safe
  have nodup := valid.1
  rw [empty,history,List.nil_append] at nodup
  obtain ⟨unique,_,fresh⟩ := List.nodup_append.mp nodup
  exact ⟨(List.reverse_perm _).nodup unique,kept,
    fun k mem old => fresh k (List.mem_reverse.mpr mem) k old rfl⟩

theorem supported_ordinary (methods : PlainMethods δ) (found : h.objects id = some cell)
    (slot : cell.forInIterator = some state) (chain : OrdinaryChain h state.object) :
    Supported δ id h := by
  intro _ _ f live current fit
  cases Option.some.inj (live.symm.trans found)
  cases Option.some.inj (current.symm.trans slot)
  have ok : OrdinaryChain h f.current := by rwa [fit.current]
  intro _ _ reachable _ q _ _ _ _ _ here holds run
  exact ok.privateFrom methods reachable q here holds run

theorem supported_parked (found : h.objects id = some cell)
    (slot : cell.forInIterator = some (parked f)) : Supported δ id h := by
  intro _ _ _ live current fit
  cases Option.some.inj (live.symm.trans found)
  cases Option.some.inj (current.symm.trans slot)
  have bad := fit.unbuffered
  contradiction

theorem supported_basic (id : ObjectId) (h : Heap) : Supported basic id h := by
  intro _ _ _ _ _ _
  exact PrivateCalls.localize (basic_private id)

end Ecma262.Runtime.Enumeration.Immediate
