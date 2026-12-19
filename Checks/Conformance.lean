import Ecma262.Runtime.Conformance

namespace Checks.Conformance

open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.Conformance

set_option maxRecDepth 4096

theorem weak_ref_omission (p : Profile) (h : Heap) (ok : OptionalProperties p h)
    (host : p.realm.browser = false) (disabled : p.hooks.weakRefConstructor = false) :
    hasOwn h (p.realm.weakProto .ref) (lit "constructor") none := by
  simpa [host,disabled] using ok.weak

theorem weak_ref_browser (p : Profile) (h : Heap) (ok : OptionalProperties p h)
    (host : p.realm.browser = true) :
    hasOwn h (p.realm.weakProto .ref) (lit "constructor")
      (some ⟨.data (.object (p.realm.weakConstructor .ref)) true,false,true⟩) := by
  simpa [host] using ok.weak

def letter : Rule := ⟨[],[.chars [65]],.always⟩
def letterGrammar : Extensions :=
  {extra := fun _ nt => if nt = .IdentityEscape then [letter] else []}

def letterParse (cfg : Config) : Derivation cfg (letterGrammar.rules cfg) (fun _ => false)
    [.call .IdentityEscape [.on .UnicodeMode]] (input [65]) [] := by
  exact .call (r := letter) (part := input [65]) (ts := [])
    (List.mem_append_right _ (.head _)) (by simp [letter])
    (.chars (ps := [65]) (ts := []) rfl .done) rfl .done

theorem no_unicode_letter (cfg : Config) : ¬allowedDerivation (letterParse cfg) := by
  intro ok
  exact ok.1 rfl ⟨65,rfl,.inl ⟨Nat.le_refl _,by decide⟩⟩

theorem letter_extension_rejected : ¬GrammarRestrictions letterGrammar :=
  fun h => no_unicode_letter {annexB := true,unicodePattern := true}
    (h.safe _ _ _ _ (letterParse _))

def badBinding : Rule :=
  ⟨[],[.call .BindingIdentifier [.off .Yield,.off .Await],.word [58]],.always⟩
def colonGrammar : Extensions :=
  {extra := fun _ nt => if nt = .Script then [badBinding] else []}
def y : Token := ⟨[121,105,101,108,100],false,[]⟩
def colon : Token := ⟨[58],true,[10,32]⟩

/-- A line terminator and whitespace do not change which token comes
immediately after the BindingIdentifier. -/
def colonParse : Derivation {} (colonGrammar.rules {}) (fun _ => false)
    [.call .Script []] [y,colon] [] := by
  refine .call (r := badBinding) (part := [y,colon]) (ts := [])
    (List.mem_append_right _ (.head _)) (by simp [badBinding]) ?_ rfl .done
  exact .call (r := ⟨[],[.word [121,105,101,108,100]],.always⟩) (part := [y]) (ts := [colon])
    (List.mem_append_left _ (.tail _ (.head _))) (by simp)
    (.word rfl .done) rfl (.word rfl .done)

theorem colon_extension_rejected : ¬GrammarRestrictions colonGrammar := by
  intro ok
  have safe := ok.safe _ _ _ _ colonParse
  exact safe.2.1.1 rfl

def imports : Extensions :=
  {extra := fun _ nt => if nt = .ImportCall then [letter] else []}

theorem import_cannot_gain_production : ¬GrammarRestrictions imports := by
  intro grammar
  have bad := grammar.importCall {} letter (List.mem_append_right _ (.head _))
  simp [rulesImportCall,letter] at bad

theorem zero_then_eight (cfg : Config) :
    forbiddenTemplateEscape cfg (input [48]) (input [56]) := by
  apply Or.inl
  refine ⟨.call (r := ⟨[],[.chars [48],.look true [[.word [[56]]],[.word [[57]]]]],.always⟩)
    (part := input [48]) (ts := input [56]) (.head _) (by simp) ?_ rfl .done⟩
  exact .chars (ps := [48]) (ts := input [56]) rfl (.look rfl .done)

theorem decimal_escape_rejected (cfg : Config) (r : Rule) :
    ¬allowedUse cfg .TemplateEscapeSequence (fun _ => false) r (input [57]) [] := by
  intro safe
  apply safe
  exact .inr ⟨.call (r := ⟨[],[.chars [57]],.always⟩) (part := input [57]) (ts := [])
    (.tail _ (.head _)) (by simp) (.chars (ps := [57]) (ts := []) rfl .done) rfl .done⟩

theorem no_html_in_module (r : Realm) (env : Env) (rule : Rule) (part suffix : Stream) :
    ¬allowedUse (ModuleBody.cfg r) .SingleLineHTMLOpenComment env rule part suffix :=
  fun h => Bool.noConfusion (h rfl)

theorem strict_octal_error (t : Token) (cfg : Config) :
    strictNode cfg true (.token .NumericLiteral t
      [.production .LegacyOctalIntegerLiteral [] (fun _ => false) []]) = .error .syntaxError := rfl

theorem strict_labelled_function :
    strictNode {annexB := true} true (.production .LabelledItem [] (fun _ => false)
      [.production .FunctionDeclaration [] (fun _ => false) []]) = .error .syntaxError := rfl

theorem strict_if_function :
    strictNode {annexB := true} true (.production .IfStatement [] (fun _ => false)
      [.production .FunctionDeclaration [] (fun _ => false) []]) = .error .syntaxError := rfl

theorem strict_for_in (cfg : Config) (n : Node) (head : StatementErrors.InitializedForIn)
    (loop : n.symbol = some .ForInOfStatement)
    (init : StatementErrors.initializedForIn? n = some head) :
    strictNode cfg true n = .error .syntaxError := by
  simp [strictNode,loop,init]
  rfl

theorem any_legacy_with (cfg : Config) :
    productions cfg .WithStatement = rulesWithStatement := rfl

theorem no_partial_accessors {p : Profile} {h : Heap}
    (ok : OptionalProperties p h)
    (installed : installedMethod p.realm h (lit "__defineGetter__") 2 .defineGetter)
    (missing : hasOwn h p.realm.objectProto (lit "__lookupSetter__") none) : False := by
  rcases ok.all_or_none with all|none
  · obtain ⟨fn,⟨c,found,prop⟩,_⟩ := all (lit "__lookupSetter__") 1 .lookupSetter
      (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨d,found',prop'⟩ := missing
    obtain rfl := Option.some.inj (found'.symm.trans found)
    rw [prop] at prop'
    contradiction
  · obtain ⟨fn,⟨c,found,prop⟩,_⟩ := installed
    obtain ⟨d,found',prop'⟩ := none (lit "__defineGetter__") 2 .defineGetter (.head _)
    obtain rfl := Option.some.inj (found'.symm.trans found)
    rw [prop] at prop'
    contradiction

theorem browser_requires_proto {p : Profile} {h : Heap}
    (ok : OptionalProperties p h) (web : p.realm.browser = true) : protoPair p.realm h := by
  simpa [web] using ok.proto

theorem reserved_positions (r : Realm) (fn : ObjectId) (recv : Value)
    (args : List Value) (op : LocaleFormatMethod) :
    builtinCall r fn (.localeFormat op) recv args = builtinCall r fn (.localeFormat op) recv [] :=
  rfl

theorem cannot_redefine {original extended : Cell} {k : Key} {a b : Property}
    (ok : ExtendsObject original extended) (initial : original.base.own k = some a)
    (later : extended.base.own k = some b) : a = b :=
  Option.some.inj ((ok.own k a initial).symm.trans later)

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell}

theorem strict_function_protected (slots : FunctionSlots)
    (kind : c.flavor = .function slots) (strict : slots.strict = true)
    (origin : Origin) (ok : creationAllowed origin c) :
    c.base.own (key "caller") = none ∧ c.base.own (key "arguments") = none :=
  ok.1 (by simp [protectedFunction,kind,strict])

theorem bound_function_protected (target : ObjectId) (recv : Value) (args : List Value)
    (kind : c.flavor = .bound target recv args) (ok : creationAllowed .other c) :
    c.base.own (key "caller") = none ∧ c.base.own (key "arguments") = none :=
  ok.1 (by simp [protectedFunction,kind])

theorem both_arguments_kinds (slots : c.parameterMap = true) (ok : creationAllowed .other c) :
    c.base.own (key "caller") = none := ok.2 (by simp [argumentsObject,slots])

theorem no_strict_getter_result {heaps : Nat → Heap} {fn getter : ObjectId} {slots : FunctionSlots}
    (safe : CallerExtension δ heaps n fn) (lookup : (heaps n).objects fn = some d)
    (accessor : d.base.own (key "caller") = some ⟨.accessor (some getter) setter,e,f⟩)
    (later : n ≤ m) (live : h'.objects o = some c) (strict : slots.strict = true)
    (kind : c.flavor = .function slots) :
    ¬Executes δ (heaps m) (.invoke getter (.call recv args)) h' (.ok (.object o)) := by
  intro returned
  have protectedGetter : safeGetter δ heaps n getter := safe.getter d _ lookup accessor
  exact protectedGetter m later recv args h' _ returned ⟨o,c,slots,rfl,live,kind,strict⟩

theorem script_report (r : Realm) (source : Source)
    (bad : ParseFailure {annexB := r.browser} .Script [] source) (fresh : h.objects o = none) :
    ∃ after errors, Runs δ h (parseScript r (.points source)) after (.ok (.error errors)) ∧
      syntaxDiagnostic r after errors ∧ after.scripts = h.scripts := by
  refine ⟨h.set o (errorCell (r.errorProto (.native .syntaxError))),⟨o,[]⟩,
    .step (.parseFailure bad) (.step (.alloc fresh) .done),?_,rfl⟩
  simp [syntaxDiagnostic,Heap.get_set]

theorem deferred_module_report (r : Realm) (source : Source)
    (bad : ParseFailure (ModuleBody.cfg r) .Module [] source) (fresh : h.objects o = none) :
    ∃ after errors, Runs δ h (parseSourceModule r (.points source)) after (.ok (.error errors)) ∧
      after.modules = h.modules ∧ Runs δ after (moduleAtEvaluation r (.error errors)) after
        (.error (.thrown (.object o))) :=
  ⟨h.set o (errorCell (r.errorProto (.native .syntaxError))), ⟨o,[]⟩,
    .step (.parseFailure bad) (.step (.alloc fresh) .done),rfl,.done⟩

theorem indirect_eval_report (p : Profile) (text : JSString)
    (bad : ParseFailure {annexB := p.realm.browser} .Script [] (UTF16.stringToCodePoints text))
    (compile : ∀ req, p.host.ensureCompile req = .done ()) :
    Runs p.dispatch h (evalAtCall p text false true) h (.error (.fault .syntaxError)) := by
  refine .step (.ensureCompile (h' := h) (result := .ok ()) ?_ rfl) (.step (.parseFailure bad) .done)
  change Runs _ _ (p.host.ensureCompile _) _ _
  rw [compile]
  exact .done

theorem runtime_fault_cannot_be_reclassified {p : Profile} {ext : Extensions}
    (ok : SourceSupport p ext h) (accepted : SourceCode.Accepted .script p.features source tree) :
    ¬Runs p.dispatch h (parseScript p.realm (.points source) none p.opts) failed (.ok (.error errors)) :=
  fun bad => (ok.scriptErrorsOnly _ _ _ bad).2.1 ⟨tree,accepted⟩

theorem locale_changes_only_relevant_methods (p : Profile) (api : LocaleAPI)
    (kind : c.flavor = .builtin (.objectProto .toLocaleString)) :
    (p.dispatchFor (some api)).body stack fn c (.call recv args) =
      p.dispatch.body stack fn c (.call recv args) := by
  simp [Profile.dispatchFor,kind,localeEntry?]

theorem selected_locale_program (p : Profile) (api : LocaleAPI) (entry : LocaleEntry)
    (kind : c.flavor = .builtin entry.code) (home : c.realm = some r) :
    (p.dispatchFor (some api)).body stack fn c (.call recv args) =
      some (withContext {realm := r,function := some fn}
        (exposeThrow r (api.method r entry recv args))) := by
  simp [Profile.dispatchFor,kind,home,localeEntry_roundtrip]

theorem dispatch_preserves_all_programs (p : Profile) (api : Option LocaleAPI) :
    preservesSemantics p (p.dispatchFor api) api := fun _ _ _ _ _ => Iff.rfl

theorem reader_preserves_isolated_surrogate :
    runtimeReader.read (.string ⟨[0xD800],by decide⟩) = [0xD800] := by decide +kernel

end Checks.Conformance
