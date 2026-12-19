module

public import Ecma262.Runtime.DateAudit.Dispatch
public import Ecma262.ValueDomain.DateAudit.Roundtrip

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open StringInstances (Query)
open WeakConstructors (Entry enter wrap)
open ValueDomain.DateAudit.Roundtrip
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {initial r : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o : ObjectId}
  {alias getter setter : Bool} {c : Cell} {t : Date.Time}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Installed.parse (ok : Installed r h alias getter setter) :
    ∃ fn, Query dispatch h (get r.dateConstructor (key "parse")) (.object fn) ∧
      Entry r h fn .dateParse (lit "parse") 1 false := by
  obtain ⟨c,live,kind,_,statics⟩ := ok.ctor
  have m : ({name := some (lit "parse"),source := .function (lit "parse") 1 .dateParse} : Row)
      ∈ ctorRows r := .tail _ (.head _)
  obtain ⟨v,made,desc,_⟩ := statics _ m
  obtain ⟨fn,rfl,_,found⟩ := made
  refine ⟨fn,?_,⟨_,found,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  change c.base.own (key "parse") = some ⟨.data (.object fn) true,false,true⟩ at desc
  let k := key "parse"
  let obj := r.dateConstructor
  have outer : (dispatch).body h.contexts obj c (.get k (.object obj)) =
      some (ordinaryGet obj k (.object obj)) := by
    simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,ordinaryBody]
  have inner : (dispatch).body h.contexts obj c (.own k) =
      some (.done (some ⟨.data (.object fn) true,false,true⟩)) := by
    simp [k,ecmaDispatch,runtimeDispatch,kind,builtinBody,ordinaryBody,desc]
  have own : Query dispatch h (invoke obj (.own k)) (some ⟨.data (.object fn) true,false,true⟩) :=
    fun _ _ => (StringInstances.invoke_iff live inner).trans (StringInstances.Query.done _ _ _ _ _)
  intro after out
  rw [get,StringInstances.invoke_iff live outer]
  unfold ordinaryGet
  exact own.bind_iff.trans (StringInstances.Query.done _ _ _ _ _)

/-- Invoke an installed formatter, look up Date.parse, then call it on
the actual result. There is no assumption that the caller is the owner. -/
def roundtrip (r : Realm) (o : ObjectId) (op : Operation) : Program Value := do
  let f ← get r.dateProto (toKey r op.prop)
  let text ← call f (.object o) []
  let parse ← get r.dateConstructor (key "parse")
  call parse (.object r.dateConstructor) [text]

theorem Installed.transfer (ok : Installed r h alias getter setter)
    (op : Operation) (on : op.enabled getter setter)
    (body : ∀ m : Heap, m.objects = h.objects →
      ParsesBack dispatch m r t (op.program r (.object o) [])) :
    Runs dispatch h (roundtrip r o op) h (.ok (.number (.ofInt t.val))) := by
  obtain ⟨fn,lookup,link,_⟩ := ok.select (initial := initial) (opts := opts)
    (host := host) (policy := policy) op on
  obtain ⟨parse,found,code⟩ := ok.parse (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  obtain ⟨text,format,parsed⟩ := body (enter h r fn) rfl
  have callText : Runs dispatch h (call (.object fn) (.object o) []) h (.ok (.string text)) :=
    link.call_iff.mpr (withContext_restores _ h (enter h r fn) _ _ _ (format.expose_normal r))
  have parseText : Runs dispatch h (call (.object parse) (.object r.dateConstructor) [.string text])
      h (.ok (.number (.ofInt t.val))) := by
    change Runs _ _ (Program.done (Value.number (DateParse.parse r text))) _ _ at parsed
    have eq := (EnvironmentRecords.finish_iff.mp parsed).2
    rw [eq]
    exact code.call_iff.mpr (.step .contexts (.step .replaceContexts (.step .replaceContexts .done)))
  unfold roundtrip
  apply lookup.bind_iff.mpr
  apply Runs.bind_normal callText
  exact found.bind_iff.mpr parseText

theorem Installed.iso (ok : Installed r h alias getter setter)
    (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val)) :
    Runs dispatch h (roundtrip r o (.standard .toISOString)) h (.ok (.number (.ofInt t.val))) := by
  apply ok.transfer (.standard .toISOString) True.intro
  intro m objects
  exact ValueDomain.DateAudit.Roundtrip.iso _ _ _ _ (objects ▸ live) slot

theorem Installed.utc (ok : Installed r h alias getter setter)
    (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val))
    (whole : Date.millisecondFromTime t = 0) :
    Runs dispatch h (roundtrip r o (.standard .toUTCString)) h (.ok (.number (.ofInt t.val))) := by
  apply ok.transfer (.standard .toUTCString) True.intro
  intro m objects
  exact ValueDomain.DateAudit.Roundtrip.utc _ _ _ _ (objects ▸ live) slot whole

theorem Installed.localString (ok : Installed r h alias getter setter)
    (live : h.objects o = some c) (slot : c.dateValue = some (Number.ofInt t.val))
    (whole : Date.millisecondFromTime t = 0)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (unique : Precise r.timeZone t ∨ Unambiguous r t)
    (fits : (localUnits r.timeZone r.timeZoneName t).length < 2^53) :
    Runs dispatch h (roundtrip r o (.zone .toString)) h (.ok (.number (.ofInt t.val))) := by
  apply ok.transfer (.zone .toString) True.intro
  intro m objects
  exact ValueDomain.DateAudit.Roundtrip.localString _ _ _ _ (objects ▸ live) slot
    whole small unique fits

end Ecma262.Runtime.DateAudit
