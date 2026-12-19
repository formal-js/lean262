module

public import Ecma262.Runtime.RegExpConstructorAudit.Identity

@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords RegExpPublic
open WeakConstructors (enter)
open RegExpReplaceAudit (readKey)
open RegExpInstances (Parsed afterAlloc)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h : Heap} {nt proto fresh err : ObjectId}
    {src mods : JSString} {mid : Heap}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem own_prototype (ins : Installed r h) :
    prototype dispatch r r.regExpConstructor h = success r.regExpProto h := by
  obtain ⟨c,found,_,tag,_⟩ := ins.ctor.live
  have desc := ins.forward
  simp only [StandardObjects.own,found,Option.bind_some,StandardObjects.constant,
    StandardObjects.Attributes.data] at desc
  have exact : TemplateAudit.Exact dispatch h (get r.regExpConstructor (key "prototype")) h
      (.object r.regExpProto) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  have read : readKey dispatch r.regExpConstructor (key "prototype") h =
      success (.object r.regExpProto) h := by
    rw [readKey,← run_invoke]
    exact funext fun z => funext fun out => propext (exact z out)
  rw [prototype,then_at read]

/-- Invalid flags or a rejected grammar parse allocate the same language
error, after prototype selection and lastIndex definition. This covers both
the lexical duplicate test and the later incompatible u/v mode test. -/
theorem syntax_error (ins : Installed r h)
    (selected : prototype dispatch r nt (enter h r r.regExpConstructor) mid (.ok proto))
    (free : mid.objects fresh = none)
    (bad : RegExp.validFlags mods = false ∨ Parsed r src mods none)
    (space : (afterAlloc mid fresh proto).objects err = none) :
    Runs dispatch h (Runtime.construct r.regExpConstructor [.string src,.string mods] (some nt))
      {(afterAlloc mid fresh proto).set err (errorCell (r.errorProto (.native .syntaxError)))
        with contexts := h.contexts} (.error (.thrown (.object err))) := by
  rw [construct_iff ins]
  refine ⟨afterAlloc mid fresh proto,_,.fault .syntaxError,?_,⟨err,space,rfl,rfl⟩,rfl⟩
  change followed (identify dispatch r (.string src)) (create dispatch r nt (.string src)
    (.string mods)) _ _ _
  simp only [identify,followed_success,create,inputs]
  refine .inl ⟨_,fresh,.inl ⟨_,_,selected,fresh,free,rfl,rfl⟩,?_⟩
  simp only [← run_initialise]
  cases split : RegExp.validFlags mods with
  | false => exact RegExpInstances.invalid_flags .done .done split
  | true =>
    exact RegExpInstances.invalid_pattern .done .done split
      (bad.resolve_left (by simp [split]))

/-- A throwing subclass prototype getter takes precedence even over
duplicate flags and an immediately unstringifiable Symbol pattern. -/
theorem prototype_throws (ins : Installed r h) {symbol : SymbolId} {reason : Value}
    (thrown : readKey dispatch nt (key "prototype") (enter h r r.regExpConstructor) mid
      (.error (.thrown reason))) :
    Runs dispatch h (Runtime.construct r.regExpConstructor [.symbol symbol,.string mods] (some nt))
      {mid with contexts := h.contexts} (.error (.thrown reason)) := by
  rw [construct_iff ins]
  refine ⟨mid,mid,.thrown reason,?_,⟨rfl,rfl⟩,rfl⟩
  change followed (identify dispatch r (.symbol symbol)) (create dispatch r nt (.symbol symbol)
    (.string mods)) _ _ _
  simp only [identify,followed_success,create,inputs]
  exact .inr ⟨_,.inr ⟨_,.inr ⟨_,thrown,rfl⟩,rfl⟩,rfl⟩

end Ecma262.Runtime.RegExpConstructorAudit
