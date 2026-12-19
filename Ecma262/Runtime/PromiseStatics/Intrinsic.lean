module

public import Ecma262.Runtime.PromiseStatics.Public
public import Ecma262.Runtime.PromiseAudit.States.Then

@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords
open WeakConstructors (enter)
open PromiseAudit (Record Ready Space initial entered store)
open PromiseAudit.States (plain)
open HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {obj executor yes no : ObjectId}
    {pair once : RecordId} {value : Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

def state (side : Bool) (v : Value) : PromiseState :=
  if side then .rejected v else .fulfilled v

def terminal (r : Realm) (h : Heap) (obj : ObjectId) (once : RecordId)
    (side : Bool) (v : Value) : Heap :=
  let updated := (store h once (.once none)).set obj (plain r (state side v))
  if side then Rejections.event updated obj .reject else updated

theorem terminal_state (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId) (side : Bool) (x : Value) :
    let z := terminal r h o id side x
    z.objects o = some (plain r (state side x)) ∧
    z.promiseRecords id = some (.once none) ∧ z.promiseJobs = h.promiseJobs ∧
    z.rejectionEvents = h.rejectionEvents ++ (if side then [(o,false)] else []) := by
  intro z
  cases side
  · exact ⟨Heap.get_set ..,PromiseAudit.stored ..,rfl,(List.append_nil _).symm⟩
  · exact ⟨Heap.get_set ..,PromiseAudit.stored ..,rfl,rfl⟩

/-- Every rejection reason, and every primitive fulfillment value, gives
a terminal state during the resolver call itself. No job is enqueued. -/
theorem settle_generated (created : PromiseAudit.Generated r h executor obj yes no pair once)
    (side : Bool) (direct : side = false → value.kind ≠ .object) :
    Runs dispatch h (call (.object (if side then no else yes)) .undefined [value])
      (terminal r h obj once side value) (.ok .undefined) := by
  cases side
  · let pre := store (entered r yes h) once (.once none)
    have live : pre.objects obj = some (initial r.promiseProto) := created.pending
    have fulfilled : Runs dispatch pre (fulfillPromise r obj value)
        (pre.set obj (plain r (.fulfilled value))) (.ok ()) :=
      (Rejections.fulfill_iff live (fs := []) (rs := []) (flag := false) rfl).mpr .done
    have eq : resolvePromiseValue r obj value = fulfillPromise r obj value := by
      cases value <;> first | rfl | exact False.elim (direct rfl rfl)
    rw [← eq] at fulfilled
    exact PromiseAudit.States.attempt created.resolveCode.code created.promiseOrEmpty
      .undefined value [] fulfilled
  · let pre := store (entered r no h) once (.once none)
    have live : pre.objects obj = some (initial r.promiseProto) := created.pending
    have rejected : Runs dispatch pre (rejectPromise r obj value)
        (Rejections.event (pre.set obj (plain r (.rejected value))) obj .reject) (.ok ()) :=
      (Rejections.reject_iff live (fs := []) (rs := []) (flag := false) rfl).mpr .done
    exact PromiseAudit.States.attempt created.rejectCode.code created.promiseOrEmpty
      .undefined value [] rejected

theorem direct_use (side : Bool) (direct : side = false → value.kind ≠ .object) :
    operation dispatch r (if side then .reject else .resolve)
      (.object r.promiseConstructor) [value] =
      wrap (settle dispatch r (.object r.promiseConstructor) value side) := by
  cases side
  · cases value <;> first | rfl | exact False.elim (direct rfl rfl)
  · rfl

theorem ready_enter (live : Ready r h) (fn : ObjectId) : Ready r (enter h r fn) :=
  ⟨⟨live.code.live⟩,live.prototype⟩

theorem intrinsic_settle (live : Ready r h) (space : Space h executor obj yes no pair once)
    (side : Bool) (direct : side = false → value.kind ≠ .object) :
    ∃ generated, PromiseAudit.Generated r generated executor obj yes no pair once ∧
      settle dispatch r (.object r.promiseConstructor) value side h
        (terminal r generated obj once side value) (.ok obj) := by
  obtain ⟨generated,made,created,_⟩ := live.capability
    (caller := caller) (opts := opts) (host := host) (policy := policy) space
  have ready : Supplied dispatch r (.object r.promiseConstructor) h
      generated ⟨obj,yes,no⟩ := PromiseAudit.capability_iff.mp made
  have action := settle_generated (caller := caller) (opts := opts) (host := host)
    (policy := policy) created side direct
  change run _ _ _ _ _ at action
  rw [run_call] at action
  have act := (call_iff (ready.callable side) .undefined [value]).mp action
  exact ⟨generated,created,.inr ⟨_,_,_,ready,act,rfl⟩⟩

theorem intrinsic (ins : Record r h) (space : Space h executor obj yes no pair once)
    (side : Bool) (direct : side = false → value.kind ≠ .object) :
    ∃ generated, PromiseAudit.Generated r generated executor obj yes no pair once ∧
      Runs dispatch h (publicCall r (if side then .reject else .resolve)
        (.object r.promiseConstructor) [value])
        (terminal r {generated with contexts := h.contexts} obj once side value) (.ok (.object obj)) := by
  obtain ⟨fn,_,observed⟩ := installed (initial := caller) (opts := opts) (host := host)
    (policy := policy) ins (if side then .reject else .resolve)
  have spare : Space (enter h r fn) executor obj yes no pair once :=
    ⟨space.free,space.separate,space.records⟩
  obtain ⟨generated,created,step⟩ := intrinsic_settle (caller := caller)
    (opts := opts) (host := host) (policy := policy) (ready_enter ins.ready fn) spare side direct
  refine ⟨generated,created,(observed _ _ _ _).mpr ?_⟩
  rw [direct_use side direct]
  refine ⟨_,.inl ⟨_,_,step,rfl,rfl⟩,?_⟩
  cases side <;> rfl

/-- For the intrinsic constructor the fresh identities and constructor
state are needed only after the callback has finished. In particular
the callback may allocate objects, enqueue jobs or modify the heap. -/
theorem intrinsic_try {id : ObjectId} {fn : Value} {args : List Value}
    (ins : Record r h) (link : Link r h .tryCall id)
    (side : Bool) (direct : side = false → value.kind ≠ .object)
    (status : Runs dispatch (enter h r id) (call fn .undefined args) mid
      (if side then .error (.thrown value) else .ok value))
    (live : Ready r mid) (space : Space mid executor obj yes no pair once) :
    ∃ generated, PromiseAudit.Generated r generated executor obj yes no pair once ∧
      Runs dispatch h (publicCall r .tryCall (.object r.promiseConstructor) (fn :: args))
        {terminal r generated obj once side value with contexts := h.contexts} (.ok (.object obj)) := by
  obtain ⟨generated,created,step⟩ := intrinsic_settle (caller := caller)
    (opts := opts) (host := host) (policy := policy) live space side direct
  refine ⟨generated,created,(observed ins link).mpr ⟨terminal r generated obj once side value,?_,rfl⟩⟩
  change run _ _ _ _ _ at status
  rw [run_call] at status
  have ok : wrap (settle dispatch r (.object r.promiseConstructor) value side) mid
      (terminal r generated obj once side value) (.ok (.object obj)) := .inl ⟨_,_,step,rfl,rfl⟩
  change attempt dispatch r (.object r.promiseConstructor) fn args _ _ _
  refine ⟨_,_,status,?_⟩
  cases side
  · cases value <;> first | exact ok | exact False.elim (direct rfl rfl)
  · exact ok

end Ecma262.Runtime.PromiseStatics
