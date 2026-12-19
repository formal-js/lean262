import Ecma262.Runtime.RegExpConstructorAudit
import Ecma262.RegExp.Reader.Escape.Series
import Ecma262.RegExp.Reader.Escape.Empty

namespace Checks.RegExpConstructorAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpConstructorAudit
open RegExpPublic (Installed)
open RegExpInstances (Parsed afterAlloc)
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h : Heap} {o err : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Ecma262.RegExp.Reader.Respell in
private theorem empty_group (standard : r.browser = false) :
    ∃ tree, Parsed r (lit "(?:)") JSString.empty (some tree) := by
  let slots : RegExp.Slots := ⟨JSString.empty,JSString.empty,Slashes.pattern false 0,false⟩
  have empty : emptySyntax slots.pattern = true := rfl
  have valid : Ready slots :=
    ⟨rfl,Slashes.parses false 0,⟨_,empty_compile _ false empty⟩,⟨_,(empty_captures empty).2⟩⟩
  obtain ⟨_,tree,parsed,_⟩ := canDisplay_empty valid rfl
  refine ⟨tree,?_⟩
  rw [Parsed,standard]
  exact parsed

/-- The same ordinary object with no RegExp internal slots is returned
unchanged by a call and copied to a new RegExp by a construct. In the
second case the pinned grammar accepts the source read from the prototype. -/
theorem call_vs_new (ins : Installed r h) (web : r.options.web.enabled = false)
    (standard : r.browser = false) (free : h.objects o = none) :
    TemplateAudit.Exact dispatch h
      (call (.object r.regExpConstructor) .undefined [.object r.regExpProto]) h
      (.object r.regExpProto) ∧
    o ≠ r.regExpProto ∧
    ∃ tree, Parsed r (lit "(?:)") JSString.empty (some tree) ∧
      Runs dispatch h (Runtime.construct r.regExpConstructor [.object r.regExpProto])
        (built h r o r.regExpProto (lit "(?:)") JSString.empty tree) (.ok o) := by
  obtain ⟨tree,parsed⟩ := empty_group standard
  have choose := own_prototype (initial := initial) (opts := opts) (host := host) (policy := policy)
    (enter_installed ins r.regExpConstructor)
  refine ⟨shortcut_proto ins web,?_,tree,parsed,?_⟩
  · obtain ⟨_,live,_⟩ := ins.prototype
    rintro rfl
    rw [live] at free
    contradiction
  · have selected : prototype dispatch r r.regExpConstructor (enter h r r.regExpConstructor)
        (enter h r r.regExpConstructor) (.ok r.regExpProto) := by rw [choose]; exact ⟨rfl,rfl⟩
    exact new_proto ins web (mid := enter h r r.regExpConstructor) selected (fresh := o) free parsed

example (ins : Installed r h) :
    TemplateAudit.Exact dispatch h (showPattern r (.object r.regExpProto) []) h
      (.string (lit "/(?:)/")) := prototype_exact ins _

theorem invalid_modes (ins : Installed r h) (free : h.objects o = none)
    (space : h.objects err = none) (distinct : err ≠ o) (src : JSString) :
    ∀ mods ∈ [lit "gg",lit "uv",lit "z"],
    Runs dispatch h (Runtime.construct r.regExpConstructor [.string src,.string mods])
      ((afterAlloc h o r.regExpProto).set err (errorCell (r.errorProto (.native .syntaxError))))
      (.error (.thrown (.object err))) := by
  intro mods mem
  have bad : RegExp.validFlags mods = false ∨ Parsed r src mods none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (RegExpInstances.incompatible _ _ _ rfl rfl)
    · exact .inl rfl
  have selected : prototype dispatch r r.regExpConstructor (enter h r r.regExpConstructor)
      (enter h r r.regExpConstructor) (.ok r.regExpProto) := by
    rw [own_prototype (enter_installed ins _)]
    exact ⟨rfl,rfl⟩
  exact syntax_error ins (mid := enter h r r.regExpConstructor) selected (fresh := o) free bad (err := err)
    (by rw [afterAlloc,Heap.get_other _ _ _ _ distinct,Heap.get_other _ _ _ _ distinct]; exact space)

end Checks.RegExpConstructorAudit
