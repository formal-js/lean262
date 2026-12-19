module

public import Ecma262.Runtime.DateAudit.Index
public import Ecma262.Runtime.MathAudit.Choice

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords StandardObjects
open StringInstances (Query)
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {op : Operation} {fn : ObjectId}
  {args : List Value} {recv : Value} {out : Outcome Value} {alias getter setter : Bool}

local notation "dispatch" => ecmaDispatch initial opts host policy

def Linked (r : Realm) (h : Heap) (op : Operation) (fn : ObjectId) :=
  Entry r h fn op.code op.name op.length false

private theorem read_property {c : Cell} (live : h.objects r.dateProto = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (desc : c.base.own k = some ⟨.data v w,false,cfg⟩) :
    Query dispatch h (get r.dateProto k) v := by
  have outer : (dispatch).body h.contexts r.dateProto c (.get k (.object r.dateProto)) =
      some (ordinaryGet r.dateProto k (.object r.dateProto)) := by
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  have inner : (dispatch).body h.contexts r.dateProto c (.own k) =
      some (.done (some ⟨.data v w,false,cfg⟩)) := by
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,desc]
  have own : Query dispatch h (invoke r.dateProto (.own k)) (some ⟨.data v w,false,cfg⟩) :=
    fun _ _ => (StringInstances.invoke_iff live inner).trans (StringInstances.Query.done _ _ _ _ _)
  intro after answer
  rw [get,StringInstances.invoke_iff live outer]
  unfold ordinaryGet
  refine own.bind_iff.trans ?_
  exact StringInstances.Query.done _ _ _ _ _

theorem Installed.constructor (ok : Installed r h alias getter setter) :
    Query dispatch h (get r.dateProto (key "constructor")) (.object r.dateConstructor) := by
  obtain ⟨p,live,kind,plain,_,_,_,_,all⟩ := ok.object
  have m : backlink r ∈ rows r alias getter setter := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))
  obtain ⟨v,made,desc,_⟩ := all _ m
  change v = .object r.dateConstructor at made
  subst v
  exact read_property live kind plain desc

theorem Installed.select (ok : Installed r h alias getter setter) (op : Operation)
    (on : op.enabled getter setter) :
    ∃ fn, Query dispatch h (get r.dateProto (toKey r op.prop)) (.object fn) ∧
      Linked r h op fn ∧
      (alias = true → op = .standard .toUTCString →
        Query dispatch h (get r.dateProto (key "toGMTString")) (.object fn)) := by
  obtain ⟨p,live,kind,plain,_,_,_,_,all⟩ := ok.object
  obtain ⟨v,made,desc,copy⟩ := all _ (op.member r alias getter setter on)
  obtain ⟨fn,rfl,_,found⟩ := made
  refine ⟨fn,read_property live kind plain desc,⟨_,found,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩,?_⟩
  · cases op <;> rfl
  · rintro rfl rfl
    exact read_property live kind plain (copy rfl)

theorem Linked.call_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Runs dispatch h (wrap r fn (op.program r recv args)) final out := by
  rw [WeakConstructors.Entry.call_iff link]
  cases op <;> rfl

/-- The effects of the method body are evaluated in the creation realm.
Native faults are published before the caller's context is restored. -/
theorem Linked.action_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    MathAudit.Public r fn (action dispatch r recv args op) h final out := by
  rw [link.call_iff,wrap,GlobalAudit.restored,← operational]
  cases out <;> simp only [MathAudit.Public,enter,run,BufferConstructors.exposed_ok,
    CollectionAbrupt.expose_error,and_comm]

theorem Linked.normal_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final (.ok value) ↔
    ∃ mid, action dispatch r recv args op (enter h r fn) mid (.ok value) ∧
      final = {mid with contexts := h.contexts} := by
  rw [link.action_iff]
  simp only [MathAudit.Public,and_comm]

theorem Linked.error_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final (.error err) ↔
    ∃ mid raw last, action dispatch r recv args op (enter h r fn) mid (.error raw) ∧
      CollectionAbrupt.Published r mid raw last err ∧ final = {last with contexts := h.contexts} := by
  rw [link.action_iff]
  exact ⟨fun ⟨last,endEq,mid,raw,run,pub⟩ => ⟨mid,raw,last,run,pub,endEq⟩,
    fun ⟨mid,raw,last,run,pub,endEq⟩ => ⟨last,endEq,mid,raw,run,pub⟩⟩

theorem Installed.public_iff (ok : Installed r h alias getter setter)
    (op : Operation) (on : op.enabled getter setter) :
    ∃ fn, Linked r h op fn ∧ ∀ recv args final out,
      Runs dispatch h (Program.bind (get r.dateProto (toKey r op.prop))
        (fun f => call f recv args)) final out ↔
      MathAudit.Public r fn (action dispatch r recv args op) h final out := by
  obtain ⟨fn,found,link,_⟩ := ok.select (initial := initial) (opts := opts) (host := host)
    (policy := policy) op on
  exact ⟨fn,link,fun _ _ _ _ => found.bind_iff.trans link.action_iff⟩

theorem Installed.alias_iff (ok : Installed r h true getter setter) :
    Runs dispatch h (Program.bind (get r.dateProto (key "toGMTString"))
      (fun f => call f recv args)) final out ↔
    Runs dispatch h (Program.bind (get r.dateProto (key "toUTCString"))
      (fun f => call f recv args)) final out := by
  obtain ⟨fn,found,_,alias⟩ := ok.select (initial := initial) (opts := opts) (host := host)
    (policy := policy) (.standard .toUTCString) True.intro
  exact (alias rfl rfl).bind_iff.trans (found.bind_iff (next := fun f => call f recv args)).symm

end Ecma262.Runtime.DateAudit
