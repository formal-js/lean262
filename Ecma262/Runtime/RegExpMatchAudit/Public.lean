module

public import Ecma262.Runtime.RegExpMatchAudit.Search
public import Ecma262.Runtime.RegExpMatchAudit.Contents
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.RegExpInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords WeakConstructors
open StandardObjects (Attributes own)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r caller : Realm} {h f : Heap} {fn : ObjectId}
  {recv : Value} {args : List Value} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

abbrev MatchEntry (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.regExpMethod .matchOne) (lit "[Symbol.match]") 1 false

abbrev SearchEntry (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.regExpMethod .search) (lit "[Symbol.search]") 1 false

private theorem observe {code : Builtin} {name : JSString}
    (entry : Entry r h fn code name 1 false)
    (body : run dispatch (builtinCall r fn code recv args opts) = sem) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn sem h f out := by
  rw [entry.call_iff,wrap,GlobalAudit.restored,← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem call_match (entry : MatchEntry r h fn) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (matchEffect dispatch r recv (argument args 0)) h f out :=
  observe entry run_match

theorem call_search (entry : SearchEntry r h fn) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (searchEffect dispatch r recv (argument args 0)) h f out :=
  observe entry run_search

def publicCall (r : Realm) (k : Key) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.regExpProto k) recv args

def Field (r : Realm) (h : Heap) (k : Key) (fn : ObjectId) : Prop :=
  ∃ c, h.objects r.regExpProto = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.own k = some (Attributes.data {} (.object fn))

theorem lookup {k : Key} (field : Field r h k fn) :
    Runs dispatch h (publicCall r k recv args) f out ↔
      Runs dispatch h (call (.object fn) recv args) f out := by
  obtain ⟨c,live,tag,typed,property⟩ := field
  have route := @RegExpInstances.ecma caller opts host policy
  have read : TemplateAudit.Exact dispatch h (get r.regExpProto k) h (.object fn) := by
    apply ProxyAudit.exact_data live _ property
    exact ⟨route _ _ _ _ tag typed,fun _ => route _ _ _ _ tag typed⟩
  exact ProxyAudit.exact_bind (k := fun function => call function recv args) read

theorem public_match (entry : MatchEntry r h fn) (field : Field r h (.sym r.matchSymbol) fn) :
    Runs dispatch h (publicCall r (.sym r.matchSymbol) recv args) f out ↔
      ArrayPublic.observe r fn (matchEffect dispatch r recv (argument args 0)) h f out :=
  (lookup field).trans (call_match entry)

theorem public_search (entry : SearchEntry r h fn) (field : Field r h (.sym r.searchSymbol) fn) :
    Runs dispatch h (publicCall r (.sym r.searchSymbol) recv args) f out ↔
      ArrayPublic.observe r fn (searchEffect dispatch r recv (argument args 0)) h f out :=
  (lookup field).trans (call_search entry)

end Ecma262.Runtime.RegExpMatchAudit
