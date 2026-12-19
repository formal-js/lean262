module

public import Ecma262.Runtime.RegExpPublic
public import Ecma262.Runtime.RegExpMatchAudit.Public
public import Ecma262.Runtime.RegExpMatchAllAudit.Public

@[expose] public section

namespace Ecma262.Runtime.RegExpPublic
open ReferenceRecords RegExpMatchAudit StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h f : Heap} {fn : ObjectId} {m : Member}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Link.field (link : Link r h m fn) (installed : Installed r h)
    (proto : m.target r = r.regExpProto) (data : m.getter = false) :
    Field r h (m.position r) fn := by
  obtain ⟨p,live,tag,typed,_⟩ := installed.prototype
  have desc := link.1
  simp only [own,proto,live,Option.bind_some,Member.descriptor,data,Bool.false_eq_true,ite_false] at desc
  exact ⟨_,live,tag,typed,desc⟩

/-- The identity is recovered from the original realm's descriptor,
before any execution. The equivalence includes re-entrant getters,
user calls and restoration of the prior context stack on abrupt exit. -/
def Public (δ : Dispatch) (r : Realm) (h : Heap) (m : Member)
    (sem : Value → List Value → Effect Value) :=
  ∃ fn, Link r h m fn ∧ ∀ recv args f out,
    (Runs δ h (publicCall r (m.position r) recv args) f out ↔
      ArrayPublic.observe r fn (sem recv args) h f out)

theorem Installed.matchOne (ok : Installed r h) :
    Public dispatch r h .matchOne (fun v xs => matchEffect dispatch r v (argument xs 0)) := by
  obtain ⟨fn,link⟩ := ok.members .matchOne rfl
  exact ⟨fn,link,fun _ _ _ _ => public_match link.2 (link.field ok rfl rfl)⟩

theorem Installed.search (ok : Installed r h) :
    Public dispatch r h .search (fun v xs => searchEffect dispatch r v (argument xs 0)) := by
  obtain ⟨fn,link⟩ := ok.members .search rfl
  exact ⟨fn,link,fun _ _ _ _ => public_search link.2 (link.field ok rfl rfl)⟩

theorem Installed.matchAll (ok : Installed r h) :
    Public dispatch r h .matchAll (fun v xs => RegExpMatchAllAudit.start dispatch r v
      (argument xs 0)) := by
  obtain ⟨fn,link⟩ := ok.members .matchAll rfl
  exact ⟨fn,link,fun _ _ _ _ => (lookup (link.field ok rfl rfl)).trans
    (RegExpMatchAllAudit.matchAll_public link.code)⟩

def nextCall (r : Realm) (v : Value) (args : List Value) : Program Value := do
  call (← get r.regExpStringIteratorProto (key "next")) v args

theorem Installed.advance (ok : Installed r h) :
    ∃ fn, Link r h .next fn ∧ ∀ recv args f out,
      (Runs dispatch h (nextCall r recv args) f out ↔
        ArrayPublic.observe r fn (RegExpMatchAllAudit.next dispatch r recv) h f out) := by
  obtain ⟨fn,link⟩ := ok.members .next rfl
  obtain ⟨p,live,tag,typed,_⟩ := ok.iterator
  have desc : own h r.regExpStringIteratorProto (key "next") =
      some (Attributes.data {} (.object fn)) := link.1
  simp only [own,live,Option.bind_some] at desc
  have read : TemplateAudit.Exact dispatch h (get r.regExpStringIteratorProto (key "next"))
      h (.object fn) := by
    apply ProxyAudit.exact_data live _ desc
    have route := @RegExpInstances.ecma initial opts host policy
    exact ⟨route _ _ _ _ tag typed,fun _ => route _ _ _ _ tag typed⟩
  refine ⟨_,link,fun recv args f out => ?_⟩
  exact (ProxyAudit.exact_bind (k := fun function => call function recv args) read).trans
    (RegExpMatchAllAudit.next_public link.code)

theorem Installed.replace (ok : Installed r h) :
    Public dispatch r h .replace (fun v xs => RegExpReplaceAudit.algorithm dispatch r v
      (argument xs 0) (argument xs 1)) := by
  obtain ⟨fn,link⟩ := ok.members .replace rfl
  refine ⟨fn,link,fun _ _ _ _ => (lookup (link.field ok rfl rfl)).trans ?_⟩
  exact RegExpMatchAllAudit.observed (op := .replace) link.code RegExpReplaceAudit.method_replace

open RegExpInstances in
def compile (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) : Effect Value :=
  fun h f out =>
    Then δ h (requireRegExp recv) f out fun a obj =>
    Then δ a (regExpArguments (argument args 0) (argument args 1) false true) f out fun b parts =>
    Then δ b (regExpInitialize r obj parts.1 parts.2) f out fun z value =>
      z = f ∧ out = .ok (.object value)

theorem Installed.compile (ok : Installed r h) (browser : r.browser = true) :
    Public dispatch r h .compile (RegExpPublic.compile dispatch r) := by
  obtain ⟨fn,link⟩ := ok.legacy browser
  refine ⟨fn,link,fun _ _ _ _ => (lookup (link.field ok rfl rfl)).trans ?_⟩
  apply RegExpMatchAllAudit.observed (op := .compile) link.code
  funext h f out
  exact propext RegExpInstances.compile_iff

end Ecma262.Runtime.RegExpPublic
