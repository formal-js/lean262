module

public import Ecma262.Runtime.Intrinsics
public import Ecma262.Runtime.ParseScript
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.Conformance
open Grammar

/-- A host adds productions to the grammar, preserving every standard
production. The restriction on ImportCall concerns its own productions,
not the language of its AssignmentExpression children. -/
structure Extensions where
  extra : Config → NT → List Rule := fun _ _ => []

def Extensions.rules (ext : Extensions) (cfg : Config) (nt : NT) : List Rule :=
  productions cfg nt ++ ext.extra cfg nt

variable {cfg : Config} {g : NT → List Rule} {ρ : Env} {body : List Atom} {ts rest : Stream}

/-- Every step of a standard parse still has its original proof. In
particular this applies to mandatory Legacy syntax such as 'with'. -/
def liftParse (ext : Extensions) {ρ body ts rest} (d : Derivation cfg (productions cfg) ρ body ts rest) :
    Derivation cfg (ext.rules cfg) ρ body ts rest :=
  match d with
  | .done => .done
  | .chars h more => .chars h (liftParse ext more)
  | .word h more => .word h (liftParse ext more)
  | .char h more => .char h (liftParse ext more)
  | .noLT h more => .noLT h (liftParse ext more)
  | .look h more => .look h (liftParse ext more)
  | .skip more => .skip (liftParse ext more)
  | .take more => .take (liftParse ext more)
  | .call rule enabled parsed check more =>
    .call (List.mem_append_left _ rule) enabled (liftParse ext parsed) check (liftParse ext more)
  | .token part more => .token (liftParse ext part) (liftParse ext more)

theorem preserves_tree (ext : Extensions)
    (d : Derivation cfg (productions cfg) ρ body ts rest) :
    (liftParse ext d).forest = d.forest := by
  induction d <;> simp [liftParse,Derivation.forest, *]

def asciiLetter (text : List Nat) : Prop :=
  ∃ ch, text = [ch] ∧ (65 ≤ ch ∧ ch ≤ 90 ∨ 97 ≤ ch ∧ ch ≤ 122)

def colonNext : Stream → Prop
  | [] => False
  | t :: _ => t.text.map Fin.val = [58]

/-- Keep the suffix for the lookahead in LegacyOctalEscapeSequence.
This distinguishes the allowed escape 0 from 0 followed by 8 or 9. -/
def standardMatch (cfg : Config) (nt : NT) (part suffix : Stream) :=
  Nonempty (Derivation cfg (productions cfg) (fun _ => false) [.call nt []]
    (part ++ suffix) suffix)

def forbiddenTemplateEscape (cfg : Config) (part suffix : Stream) : Prop :=
  standardMatch cfg .LegacyOctalEscapeSequence part suffix ∨
  standardMatch cfg .NonOctalDecimalEscapeSequence part suffix

def htmlProduction (nt : NT) : Bool :=
  [.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,.HTMLCloseComment,
    .SingleLineDelimitedComment,.FirstCommentLine,.SingleLineDelimitedCommentChars,
    .SingleLineNotAsteriskChar,.SingleLinePostAsteriskCommentChars,
    .SingleLineNotForwardSlashOrAsteriskChar,.WhiteSpaceSequence,.SingleLineDelimitedCommentSequence].contains nt

/-- The distinction is at the use of a production, including its actual
parameters and unconsumed tokens. A label uses LabelIdentifier, not
BindingIdentifier. The negative syntax checks are local to the match. -/
def allowedUse (cfg : Config) (nt : NT) (env : Env) (rule : Rule) (part suffix : Stream) : Prop :=
  match nt with
  | .BindingIdentifier => ¬colonNext suffix
  | .IdentityEscape => env .UnicodeMode = true → ¬asciiLetter (spelling part)
  | .TemplateEscapeSequence => ¬forbiddenTemplateEscape cfg part suffix
  | .ImportCall => rule ∈ rulesImportCall
  | .Comment | .MultiLineComment | .InputElementHashbangOrRegExp =>
    cfg.moduleGoal = true →
      rule ∉ productions {cfg with annexB := true, moduleGoal := false} nt ∨
      rule ∈ productions {cfg with moduleGoal := true} nt
  | _ => cfg.moduleGoal = true → htmlProduction nt = false

def allowedDerivation {ρ body ts rest} (d : Derivation cfg g ρ body ts rest) : Prop :=
  match d with
  | .done => True
  | .chars _ more | .word _ more | .char _ more | .noLT _ more
  | .look _ more | .skip more | .take more => allowedDerivation more
  | .call (nt := nt) (r := r) (part := part) (ts := suffix) (ρ := env) (args := args)
      _ _ sub _ more =>
    allowedUse cfg nt (bindArgs cfg env args) r part suffix ∧
      allowedDerivation sub ∧ allowedDerivation more
  | .token (nt := nt) (ts := suffix) part more =>
    (nt = .BindingIdentifier → ¬colonNext suffix) ∧ allowedDerivation part ∧ allowedDerivation more

/-- The unmodified language cannot use a syntax exception. A change
must occur at a production actually used to derive the text. -/
def usesExtra {ρ body ts rest} (d : Derivation cfg g ρ body ts rest) : Prop :=
  match d with
  | .done => False
  | .chars _ more | .word _ more | .char _ more | .noLT _ more
  | .look _ more | .skip more | .take more => usesExtra more
  | .call (nt := nt) (r := r) _ _ sub _ more =>
    r ∉ productions cfg nt ∨ usesExtra sub ∨ usesExtra more
  | .token part more => usesExtra part ∨ usesExtra more

theorem no_extra_in_standard (d : Derivation cfg (productions cfg) ρ body ts rest) :
    ¬usesExtra d := by
  induction d <;> simp_all [usesExtra]

/-- Strictness must be recomputed at nested functions, classes and
directives. Parsing a Script initially in non-strict mode is insufficient. -/
def strictNode (cfg : Config) (strict : Bool) (node : Node) : ModuleResult Unit := do
  unless strict || cfg.moduleGoal do return ()
  match node.symbol with
  | some .NumericLiteral =>
    unless validNumeric true node do throw .syntaxError
  | some .LegacyOctalIntegerLiteral | some .NonOctalDecimalIntegerLiteral => throw .syntaxError
  | some .EscapeSequence =>
    -- Annex C prohibits these two productions even in extensions.
    -- The regexp CharacterEscape production may use the same octal
    -- nonterminal, so rejecting every occurrence of its child is wrong.
    match node.children with
    | [.production .LegacyOctalEscapeSequence ..]
    | [.production .NonOctalDecimalEscapeSequence ..] => throw .syntaxError
    | _ => return ()
  | some .LabelledItem | some .Block | some .CaseBlock | some .IfStatement =>
    validStatementNode {cfg with strict := true} false false node
  | some .ForInOfStatement =>
    if (StatementErrors.initializedForIn? node).isSome then throw .syntaxError
  | _ => return ()

def strictChecks (origin : StrictOrigin) (cfg : Config) (tree : Node) : Prop :=
  forEachWithStrictness origin tree (strictNode cfg) = .ok ()

def legacySites (origin : StrictOrigin) (cfg : Config) (tree : Node)
    (path : List Nat) (body : Node) : Syntax.Translation (List Grammar.LegacyFunctions.Site) :=
  match isStrict origin tree path with
  | some strict => Runtime.LegacyFunctions.forCode body (cfg.annexB && !cfg.moduleGoal && !strict) path
  | none => .error (.unsupported body.symbol)

theorem no_strict_sites (origin : StrictOrigin) (tree : Node) (path : List Nat)
    (body : Node) (h : isStrict origin tree path = some true) :
    legacySites origin cfg tree path body = .ok [] := by
  simp [legacySites,h,Runtime.LegacyFunctions.forCode]
  rfl

/-- Restrictions on extensions to productions, including lexical and
regular expression productions. The second clause quantifies over full
derivations so that a suffix is considered only in a real containing
production, not an arbitrary string supplied after a standalone parse. -/
structure GrammarRestrictions (ext : Extensions) : Prop where
  importCall : ∀ cfg r, r ∈ ext.rules cfg .ImportCall → r ∈ rulesImportCall
  safe : ∀ cfg nt args stream, ∀ d : Derivation cfg (ext.rules cfg) (fun _ => false)
    [.call nt args] stream [], allowedDerivation d
  moduleLexical : ∀ cfg, cfg.moduleGoal = true → ∀ (goal : Goal) src suffix,
    ∀ d : Derivation cfg (ext.rules cfg) (fun _ => false) [.call goal.nt []]
      (input src) (input suffix), allowedDerivation d

def regularExpressions (tree : Node) : List Node :=
  tree.fold fun n below => match n with
    | .token .RegularExpressionLiteral .. => [n]
    | _ => below.flatten

/-- An actual source tree and parse witness for the syntax in question.
The host can add syntax; it cannot repurpose an existing valid program.
In particular, outsideFragment does not prove a parse rejection. -/
def rejected (entry : SourceCode.Entry) (features : SourceCode.Features) (source : Source) :=
  let c := entry.config features
  ParseFailure c entry.goal [] source ∨ SupplementalFailure c entry.goal [] source ∨
  cannotParse c entry.goal [] source ∨
  ∃ tree, ASI.RefinedText c entry.goal [] source tree ∧
    (SourceCode.check entry features tree = .error .syntaxError ∨
      ∃ literal, literal ∈ regularExpressions tree ∧ RegExp.literalEarlyError c.annexB literal)

def patternRejected (annexB : Bool) (pattern flags : JSString) : Prop :=
  RegExp.validFlags flags = false ∨
    RegExp.ParsePattern annexB
      (RegExp.text pattern (RegExp.hasEitherUnicodeFlag (RegExp.modeOf flags)))
      (flags.val.contains 117) (flags.val.contains 118) none

/-- The grammar change has a corresponding standard rejection. The ASI
witness is supplied at the token level, including the exact raw source. -/
structure AdditionalSource (ext : Extensions) (entry : SourceCode.Entry)
    (features : SourceCode.Features) (source : Source) where
  syntaxError : rejected entry features source
  notStandard : ¬∃ tree, SourceCode.Accepted entry features source tree
  stream : Stream
  tokens : Stream
  scan : ∃ goals, Scan (entry.config features) true [] goals source stream
  parse : Derivation (entry.config features) (ext.rules (entry.config features))
    (fun _ => false) [.call entry.goal []] tokens []
  insertions : ∃ marks, ASI.Steps (entry.config features) entry.goal [] []
    stream tokens marks (ASI.roles .other parse)
  tree : Node
  root : parse.forest = [tree]
  additional : usesExtra parse
  strictOriginal : ∀ original, ASI.RefinedText (entry.config features) entry.goal [] source original →
      strictChecks entry.origin (entry.config features) original
  strict : strictChecks entry.origin (entry.config features) tree

/-- The Pattern goal consumes the flag-dependent code point stream
directly. A flags-only extension can retain the unmodified grammar. -/
structure AdditionalPattern (ext : Extensions) (annexB : Bool) (pattern flags : JSString) where
  syntaxError : patternRejected annexB pattern flags
  named : Bool
  count : Nat
  parse : let unicode := RegExp.hasEitherUnicodeFlag (RegExp.modeOf flags)
          let c := RegExp.PatternGrammar.config annexB unicode named count
          Derivation c (ext.rules c) (fun _ => false)
            [.call .Pattern (RegExp.PatternGrammar.arguments unicode
              (flags.val.contains 118) named)] (input (RegExp.text pattern unicode)) []
  additional : usesExtra parse ∨
    ∃ d : Derivation {annexB} (ext.rules {annexB}) (fun _ => false)
      [.call .RegularExpressionFlags []] (input (UTF16.stringToCodePoints flags)) [],
      RegExp.validFlags flags = false ∧ usesExtra d

/-- A strict function is an ECMAScript function with strict code. A
strict call site's mode, or the absence of a non-strict this binding,
is insufficient to establish this. -/
def strictFunction (h : Heap) (v : Value) : Prop :=
  ∃ o c slots, v = .object o ∧ h.objects o = some c ∧ c.flavor = .function slots ∧
    slots.strict = true

def protectedSyntax (nt : NT) : Bool :=
  [.ArrowFunction,.MethodDefinition,.GeneratorDeclaration,.GeneratorExpression,
    .AsyncGeneratorDeclaration,.AsyncGeneratorExpression,.ClassDeclaration,.ClassExpression,
    .AsyncFunctionDeclaration,.AsyncFunctionExpression,.AsyncArrowFunction].contains nt

inductive Origin where
  | source (definition : Node)
  | dynamic (kind : SourceCode.DynamicKind)
  | builtin
  | bound
  | argumentsObject
  | other

def Origin.restricted : Origin → Bool
  | .source tree => tree.symbol.any protectedSyntax
  | .dynamic k => k != .normal
  | .builtin | .bound => true
  | _ => false

def protectedFunction (origin : Origin) (cell : Cell) : Bool :=
  origin.restricted || match cell.flavor with
    | .function s => s.strict || s.asynchronous || s.classConstructor ||
        s.thisMode == .lexical || cell.homeObject.isSome ||
        s.code.symbol == some .GeneratorBody || s.code.symbol == some .AsyncGeneratorBody
    | .builtin .. | .bound .. | .revoker .. => true
    | _ => false

def argumentsObject (origin : Origin) (cell : Cell) : Bool :=
  cell.parameterMap || (match origin with | .argumentsObject => true | _ => false) ||
    (match cell.flavor with | .mappedArguments .. => true | _ => false)

/-- This is an allocation-time requirement. The mandated later
AddRestrictedFunctionProperties on %Function.prototype% and user
definitions after creation are not allocation-time extensions. -/
def creationAllowed (origin : Origin) (cell : Cell) : Prop :=
  (protectedFunction origin cell = true →
    cell.base.own (key "caller") = none ∧ cell.base.own (key "arguments") = none) ∧
  (argumentsObject origin cell = true → cell.base.own (key "caller") = none)

/-- A getter installed as a caller extension must be safe even if it is
extracted and invoked with a different receiver or arguments, or after
the original property has been deleted. -/
def safeGetter (δ : Dispatch) (heaps : Nat → Heap) (first : Nat) (getter : ObjectId) : Prop :=
  ∀ n, first ≤ n → ∀ recv args h' result,
    Executes δ (heaps n) (.invoke getter (.call recv args)) h' (.ok result) →
    ¬strictFunction h' result

def safeCallerProperty (δ : Dispatch) (heaps : Nat → Heap) (first : Nat)
    (h : Heap) (prop : Property) : Prop :=
  match prop.fields with
  | .data v _ => ¬strictFunction h v
  | .accessor (some getter) _ => safeGetter δ heaps first getter
  | .accessor none _ => True

/-- Quantify over both observable internal methods, even for exotic
objects where inspecting the physical property map is not sufficient. -/
structure CallerExtension (δ : Dispatch) (heaps : Nat → Heap) (n : Nat) (fn : ObjectId) : Prop where
  get : ∀ receiver h' result,
    Executes δ (heaps n) (.invoke fn (.get (key "caller") receiver)) h' (.ok result) →
    ¬strictFunction h' result
  own : ∀ h' prop,
    Executes δ (heaps n) (.invoke fn (.own (key "caller"))) h' (.ok (some prop)) →
    safeCallerProperty δ heaps n h' prop
  getter : ∀ c p, (heaps n).objects fn = some c → c.base.own (key "caller") = some p →
    safeCallerProperty δ heaps n (heaps n) p

theorem no_builtin_caller (r : Realm) (code : Builtin) (proto : Option ObjectId) :
    creationAllowed .builtin (builtinCell r code proto) :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

theorem no_arguments_caller (r : Realm) :
    creationAllowed .argumentsObject
      {base := Ordinary.create (some r.objectProto), parameterMap := true} :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

/-- Profile of the optional clauses selected by this runtime. Browser profiles
force the Annex B branches and normative optional properties. -/
structure Profile where
  realm : Realm
  host : Host := {}
  hooks : RealmHooks := {}
  opts : ScriptSyntax.Options := {}
  proto : Bool := false
  accessors : Bool := false
  oldDate : Bool := false
  sortPolicy : Option Sort.Policy := none
  htmlDDA : realm.browser = true → realm.options.web.enabled = true

def Profile.dispatch (p : Profile) :=
  ecmaDispatch p.realm p.opts p.host p.sortPolicy

def Profile.initialize (p : Profile) : Program Unit :=
  initializeHostDefinedRealm p.realm p.hooks p.proto p.accessors p.oldDate

def Profile.features (p : Profile) := sourceFeatures p.realm p.opts

theorem Profile.browser_features (p : Profile) (web : p.realm.browser = true) :
    p.features.annexB = true ∧ p.features.catchVariables = true ∧
    p.features.callTargets = true ∧ p.realm.options.web.enabled = true := by
  exact ⟨web,by simp [features,sourceFeatures,web],by simp [features,sourceFeatures,web],p.htmlDDA web⟩

def hasOwn (h : Heap) (object : ObjectId) (name : JSString) (prop : Option Property) :=
  ∃ c, h.objects object = some c ∧ c.base.own (.str name) = prop

def installedFunction (r : Realm) (h : Heap) (o : ObjectId) (code : Builtin)
    (name : JSString) (length : Nat) :=
  ∃ c, h.objects o = some c ∧ c.flavor = .builtin code ∧ c.realm = some r ∧
    c.callable = true ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some ⟨.data (.string name) false,false,true⟩ ∧
    c.base.own lengthKey = some ⟨.data (.number (Number.ofInt length)) false,false,true⟩

def protoPair (r : Realm) (h : Heap) :=
  ∃ g s, hasOwn h r.objectProto (lit "__proto__")
    (some ⟨.accessor (some g) (some s),false,true⟩) ∧
    installedFunction r h g (.objectProto .getProto) (lit "get __proto__") 0 ∧
    installedFunction r h s (.objectProto .setProto) (lit "set __proto__") 1

def legacyMethods : List (JSString × Nat × ObjectProtoMethod) :=
  [(lit "__defineGetter__",2,.defineGetter),(lit "__defineSetter__",2,.defineSetter),
   (lit "__lookupGetter__",1,.lookupGetter),(lit "__lookupSetter__",1,.lookupSetter)]

def installedMethod (r : Realm) (h : Heap) (name : JSString) (arity : Nat) (op : ObjectProtoMethod) :=
  ∃ fn, hasOwn h r.objectProto name (some ⟨.data (.object fn) true,false,true⟩) ∧
    installedFunction r h fn (.objectProto op) name arity

/-- Enabling just one method in the legacy group is not a profile.
The descriptors refer to actual callable objects with the corresponding
built-in code, including both halves of the accessor pair. -/
structure OptionalProperties (p : Profile) (h : Heap) : Prop where
  shared : hasOwn h p.realm.globalObject (lit "SharedArrayBuffer")
    (if p.hooks.sharedAccess.exposed then
      some ⟨.data (.object p.realm.sharedArrayBufferConstructor) true,false,true⟩ else none)
  proto : if p.realm.browser || p.proto then protoPair p.realm h
    else hasOwn h p.realm.objectProto (lit "__proto__") none
  methods : ∀ name n op, (name,n,op) ∈ legacyMethods →
    if p.realm.browser || p.accessors then installedMethod p.realm h name n op
    else hasOwn h p.realm.objectProto name none
  weak : hasOwn h (p.realm.weakProto .ref) (lit "constructor")
    (if p.realm.browser || p.hooks.weakRefConstructor then
       some ⟨.data (.object (p.realm.weakConstructor .ref)) true,false,true⟩ else none)

theorem OptionalProperties.all_or_none {p : Profile} {h : Heap} (ok : OptionalProperties p h) :
    (∀ name n op, (name,n,op) ∈ legacyMethods → installedMethod p.realm h name n op) ∨
    (∀ name n op, (name,n,op) ∈ legacyMethods → hasOwn h p.realm.objectProto name none) := by
  cases enabled : p.realm.browser || p.accessors with
  | false => exact .inr fun name n op mem => by simpa [enabled] using ok.methods name n op mem
  | true => exact .inl fun name n op mem => by simpa [enabled] using ok.methods name n op mem

/-- ECMA-402 replaces precisely these locale-sensitive entry points.
Object.prototype.toLocaleString remains the ECMA-262 algorithm even
when ECMA-402 is present. -/
inductive LocaleEntry where
  | compare | lower | upper | format (op : LocaleFormatMethod) | array | typed

def LocaleEntry.code : LocaleEntry → Builtin
  | .compare => .localeCompare
  | .lower => .localeLower
  | .upper => .localeUpper
  | .format op => .localeFormat op
  | .array => .array .toLocaleString
  | .typed => .typedMethod .toLocaleString

/-- Extensional comparison of runtime algorithms, including their
abrupt completions, side effects and nondeterministic alternatives. -/
def sameBehavior (δ : Dispatch) (a b : Program α) : Prop :=
  ∀ h h' result, Runs δ h a h' result ↔ Runs δ h b h' result

/-- The reference API is external to ECMA-262. The reference edition
is the latest compatible ECMA-402. An implementation supplying an
internationalization API must agree both on its installed API and on
all invocations of the affected built-in methods. -/
structure LocaleAPI where
  install : Realm → Program Unit
  method : Realm → LocaleEntry → Value → List Value → Program Value

def matchesLocale (δ : Dispatch) (r : Realm) (reference implementation : LocaleAPI) :=
  sameBehavior δ (implementation.install r) (reference.install r) ∧
    ∀ entry recv args, sameBehavior δ (implementation.method r entry recv args)
      (reference.method r entry recv args)

def localeAllowed (δ : Dispatch) (r : Realm) (reference : LocaleAPI)
    (api : Option LocaleAPI)
    (method : ObjectId → LocaleEntry → Value → List Value → Program Value) : Prop :=
  match api with
  | none => ∀ fn entry recv args, sameBehavior δ (method fn entry recv args)
      (builtinCall r fn entry.code recv args)
  | some implementation => matchesLocale δ r reference implementation ∧
    ∀ fn entry recv args, sameBehavior δ (method fn entry recv args)
      (implementation.method r entry recv args)

/-- Additional implementation types and values are permitted. Projecting
one of the standard values must recover both its type and its identity;
the host can also have values outside the image. -/
structure ValueRepresentation (Types Values : Type) where
  encodeKind : Ecma262.Kind → Types
  decodeKind : Types → Option Ecma262.Kind
  encode : Value → Values
  decode : Values → Option Value
  typeOf : Values → Types
  kindRoundTrip : ∀ k, decodeKind (encodeKind k) = some k
  roundTrip : ∀ v, decode (encode v) = some v
  typeCorrect : ∀ v, typeOf (encode v) = encodeKind v.kind

theorem ValueRepresentation.injective {T V} (repr : ValueRepresentation T V) {x y : Value}
    (eq : repr.encode x = repr.encode y) : x = y :=
  Option.some.inj ((repr.roundTrip x).symm.trans ((congrArg repr.decode eq).trans (repr.roundTrip y)))

def runtimeValues : ValueRepresentation Ecma262.Kind Value :=
  ⟨id,some,id,some,Value.kind,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The Unicode and ISO repertoire is the full code point range. The
identifier tables come from the pinned DerivedCoreProperties.txt.
No Unicode normalization or replacement of isolated surrogates is
performed while converting source input. -/
structure SourceReader where
  read : SourceText → Source
  identifierStart : CodePoint → Bool
  identifierContinue : CodePoint → Bool

structure SourceAgreement (reader : SourceReader) : Prop where
  text : ∀ src, reader.read src = src.pointsOf
  start : ∀ ch, reader.identifierStart ch = ID_Start ch.val
  cont : ∀ ch, reader.identifierContinue ch = ID_Continue ch.val

def runtimeReader : SourceReader :=
  ⟨SourceText.pointsOf,fun ch => ID_Start ch.val,fun ch => ID_Continue ch.val⟩

theorem runtime_source : SourceAgreement runtimeReader := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Extensions may add properties but cannot replace specified ones.
The required relative creation order also survives insertion of extra keys.
These are initial properties, before user code can legally mutate them. -/
structure ExtendsObject (standard actual : Cell) : Prop where
  flavor : actual.flavor = standard.flavor
  callable : actual.callable = standard.callable
  constructor : actual.constructor = standard.constructor
  prototype : actual.base.prototype = standard.base.prototype
  extensible : actual.base.extensible = standard.base.extensible
  order : standard.base.order.Sublist actual.base.order
  own : ∀ k prop, standard.base.own k = some prop → actual.base.own k = some prop

def localeEntry? : Builtin → Option LocaleEntry
  | .localeCompare => some .compare
  | .localeLower => some .lower
  | .localeUpper => some .upper
  | .localeFormat op => some (.format op)
  | .array .toLocaleString => some .array
  | .typedMethod .toLocaleString => some .typed
  | _ => none

theorem localeEntry_roundtrip (entry : LocaleEntry) :
    localeEntry? entry.code = some entry := by cases entry <;> rfl

/-- The API replaces only the specified call algorithms. It cannot
change a constructor, other internal method, or non-locale builtin. -/
def Profile.dispatchFor (p : Profile) : Option LocaleAPI → Dispatch
  | none => p.dispatch
  | some api => {p.dispatch with body := fun stack fn c m =>
      match c.flavor, m with
      | .builtin code, .call recv args =>
        match localeEntry? code with
        | none => p.dispatch.body stack fn c (.call recv args)
        | some entry => c.realm.map fun r =>
          withContext {realm := r, function := some fn}
            (exposeThrow r (api.method r entry recv args))
      | _, method => p.dispatch.body stack fn c method}

def Profile.initializeFor (p : Profile) : Option LocaleAPI → Program Unit
  | none => p.initialize
  | some api => do
    p.initialize
    api.install p.realm

/-- Standard behavior is compared with the same host, choices, and
extended heap. Additional global bindings are thus visible during name
resolution. In particular an extension can turn an unresolvable name
into a reference without changing GetValue or ReferenceError. -/
def preservesSemantics (p : Profile) (δ : Dispatch) (api : Option LocaleAPI) :=
  ∀ (α : Type) (action : Program α) h h' result,
    Runs δ h action h' result ↔ Runs (p.dispatchFor api) h action h' result

/-- A diagnostic is an actual ECMAScript SyntaxError in the realm. -/
def syntaxDiagnostic (r : Realm) (h : Heap) (errors : SyntaxErrors) : Prop :=
  ∀ o ∈ errors.first :: errors.more, h.objects o = some (errorCell (r.errorProto (.native .syntaxError)))

/-- Scripts are reported by ParseScript. For modules the parse returns
the diagnostic list to the host, which retains it until evaluation would
have taken place. In particular no link or initialization operation is
run in that branch. -/
def moduleAtEvaluation (r : Realm) (parsed : ParseResult ModuleId)
    (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  match parsed with
  | .error errors => .fail (.thrown (.object errors.first))
  | .ok m => do
    linkModule m opts
    evaluateModule r m opts

theorem rejected_module_never_initialized (δ : Dispatch) (r : Realm) (errors : SyntaxErrors)
    {h h' result} (run : Runs δ h (moduleAtEvaluation r (.error errors)) h' result) :
    h' = h ∧ result = .error (.thrown (.object errors.first)) := by
  cases run
  exact ⟨rfl,rfl⟩

/-- Script and module checks are phrased as positive obligations on the
existing parser. Completeness is an obligation, not an inference from
failure to construct a successful derivation. -/
structure SourceSupport (p : Profile) (ext : Extensions) (h : Heap) : Prop where
  script : ∀ src tree, SourceCode.Accepted .script p.features src tree →
    ∃ h' id, Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨p.realm,tree,none⟩
  module : ∀ src tree, SourceCode.Accepted .module p.features src tree →
    ∃ h' id record entries tla, Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts)
      h' (.ok (.ok id)) ∧ h'.modules id = some record ∧
      record.code = .source tree entries tla ∧ record.environment = none
  badScript : ∀ src, rejected .script p.features src →
    (∃ h' errors, Runs p.dispatch h (parseScript p.realm (.points src) none p.opts)
      h' (.ok (.error errors)) ∧ syntaxDiagnostic p.realm h' errors ∧ h'.scripts = h.scripts) ∨
    Nonempty (AdditionalSource ext .script p.features src)
  badModule : ∀ src, rejected .module p.features src →
    (∃ h' errors, Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts)
      h' (.ok (.error errors)) ∧ syntaxDiagnostic p.realm h' errors ∧ h'.modules = h.modules) ∨
    Nonempty (AdditionalSource ext .module p.features src)

  scriptErrorsOnly : ∀ src h' errors,
    Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h' (.ok (.error errors)) →
      rejected .script p.features src ∧ (¬∃ tree, SourceCode.Accepted .script p.features src tree) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.scripts = h.scripts
  moduleErrorsOnly : ∀ src h' errors,
    Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts) h' (.ok (.error errors)) →
      rejected .module p.features src ∧ (¬∃ tree, SourceCode.Accepted .module p.features src tree) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.modules = h.modules
  scriptSuccess : ∀ src h' id,
    Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h' (.ok (.ok id)) →
      (∃ tree, SourceCode.Accepted .script p.features src tree) ∨
      Nonempty (AdditionalSource ext .script p.features src)
  moduleSuccess : ∀ src h' id,
    Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts) h' (.ok (.ok id)) →
      (∃ tree, SourceCode.Accepted .module p.features src tree) ∨
      Nonempty (AdditionalSource ext .module p.features src)

/-- Dynamic compilation has three goals, not just the final expression.
The source assembly and strictness are the same as in CreateDynamicFunction. -/
structure Fragment (ext : Extensions) (cfg : Config) (nt : NT) (args : List Argument)
    (text : JSString) where
  stream : Stream
  tokens : Stream
  scan : ∃ goals, Scan cfg false [] goals (UTF16.stringToCodePoints text) stream
  parse : Derivation cfg (ext.rules cfg) (fun _ => false) [.call nt args] tokens []
  insertions : ∃ marks, ASI.Steps cfg nt args [] stream tokens marks (ASI.roles .other parse)
  tree : Node
  root : parse.forest = [tree]

structure AdditionalDynamic (ext : Extensions) (features : SourceCode.Features)
    {kind : SourceCode.DynamicKind} {parameters body}
    (source : SourceCode.DynamicSource kind parameters body) where
  notStandard : ¬∃ p b e, SourceCode.DynamicAccepted features source p b e
  params : Fragment ext (SourceCode.dynamicParseConfig features)
    .FormalParameters kind.parameterFlags source.joined
  code : Fragment ext (SourceCode.dynamicParseConfig features)
    kind.bodyGoal kind.bodyFlags source.bodyParse
  full : Fragment ext (SourceCode.dynamicParseConfig features) kind.expressionGoal [] source.full
  additional : usesExtra params.parse ∨ usesExtra code.parse ∨ usesExtra full.parse
  paramMode : strictChecks (.dynamicFunction code.tree) (SourceCode.dynamicParseConfig features) params.tree
  bodyMode : strictChecks (.dynamicFunction code.tree) (SourceCode.dynamicParseConfig features) code.tree
  exprMode : strictChecks .script (SourceCode.dynamicParseConfig features) full.tree

def checkDynamic (features : SourceCode.Features) {kind : SourceCode.DynamicKind}
    {parameters body} (source : SourceCode.DynamicSource kind parameters body) : Program Unit := do
  let c := SourceCode.dynamicParseConfig features
  let p ← parseGoal c .FormalParameters kind.parameterFlags source.joined
  checkSourceResult (SourceCode.checkParameterFragment features p)
  let b ← parseGoal c kind.bodyGoal kind.bodyFlags source.bodyParse
  checkSourceResult (SourceCode.checkTree (SourceCode.dynamicConfig features b) features b)
  let e ← parseGoal c kind.expressionGoal [] source.full
  checkSourceResult (SourceCode.checkTree c features e)
  unless allPrivateIdentifiersValid e [] do return ← .raise .syntaxError

/-- Host behavior at syntax-extension sites must be witnessed by an
actual added parse and by the original operation's SyntaxError. Other
errors cannot take this branch. The replacement starts at the throw
site, after any observable work preceding syntax analysis. -/
inductive ParseSite where
  | source (entry : SourceCode.Entry) (features : SourceCode.Features) (source : Source)
  | regexp (annexB : Bool) (pattern flags : JSString)
  | dynamic (features : SourceCode.Features) {kind : SourceCode.DynamicKind}
      {parameters body} (source : SourceCode.DynamicSource kind parameters body)

def ParseSite.added (ext : Extensions) : ParseSite → Prop
  | .dynamic features src => Nonempty (AdditionalDynamic ext features src)
  | .source entry features src => Nonempty (AdditionalSource ext entry features src)
  | .regexp annexB pattern flags => Nonempty (AdditionalPattern ext annexB pattern flags)

def ParseSite.original : ParseSite → Program Unit
  | .dynamic features src => checkDynamic features src
  | .source entry features src => do
    let some tree ← Program.issue (.parse (entry.config features) entry.goal [] src) |
      .raise .syntaxError
    sourceLiterals features.annexB tree (SourceCode.check entry features tree)
    checkSourceResult (SourceCode.check entry features tree)
  | .regexp annexB pattern flags => do
    unless RegExp.validFlags flags do return ← .raise .syntaxError
    let some _ ← Program.issue (.parsePattern annexB pattern flags) | .raise .syntaxError
    return ()

inductive AtParseSite (δ : Dispatch) (ext : Extensions) (site : ParseSite)
    (replacement : Program Unit) : Heap → Heap → Outcome Unit → Prop
  | specified (run : Runs δ h site.original h' result) : AtParseSite δ ext site replacement h h' result
  | extended (authorized : GrammarRestrictions ext) (added : site.added ext)
      (syntaxError : Runs δ h site.original atThrow (.error (.fault .syntaxError)))
      (host : Runs δ atThrow replacement h' result) :
      AtParseSite δ ext site replacement h h' result

theorem AtParseSite.unchanged {δ ext site replacement h h' result}
    (run : AtParseSite δ ext site replacement h h' result)
    (noExtension : ¬site.added ext) : Runs δ h site.original h' result := by
  cases run with
  | specified run => exact run
  | extended _ added => exact False.elim (noExtension added)

/-- The eval operation itself performs parsing and the source checks.
The caller's strictness applies only to a direct call. -/
def evalAtCall (p : Profile) (text : JSString) (direct callerStrict : Bool) :=
  performEval p.realm (.string text) (direct && callerStrict) direct p.opts

/-- No syntaxError handling branch is available when only the standard
productions are installed, regardless of any host replacement supplied. -/
theorem no_fallback {δ site replacement h h' result}
    (run : AtParseSite δ {} site replacement h h' result) : Runs δ h site.original h' result := by
  apply run.unchanged
  have onlyStandard {cfg : Config} {ρ body ts rest}
      (d : Derivation cfg (({} : Extensions).rules cfg) ρ body ts rest) : ¬usesExtra d := by
    have same : ({} : Extensions).rules cfg = productions cfg := by
      funext nt
      simp [Extensions.rules]
    revert d
    rw [same]
    exact no_extra_in_standard
  cases site with
  | source => rintro ⟨added⟩; exact onlyStandard added.parse added.additional
  | dynamic =>
    rintro ⟨added⟩
    rcases added.additional with params|code|expr
    · exact onlyStandard added.params.parse params
    · exact onlyStandard added.code.parse code
    · exact onlyStandard added.full.parse expr
  | regexp =>
    rintro ⟨added⟩
    rcases added.additional with extra|⟨d,_,extra⟩
    · exact onlyStandard added.parse extra
    · exact onlyStandard d extra

/-- An installation obligation for a particular initialization and
subsequent observations. This states conformance conditions on actual
runs. It does not assert that every obligation has been discharged. -/
structure Installation (p : Profile) (ext : Extensions) (δ : Dispatch)
    (api : Option LocaleAPI) (before initialized : Heap) : Prop where
  grammar : GrammarRestrictions ext
  behavior : preservesSemantics p δ api
  initializedBy : Runs δ before (p.initializeFor api) initialized (.ok ())
  optional : OptionalProperties p initialized
  parser : SourceSupport p ext initialized

/-- A trace of the host installation, including the time at which
additional function properties are supplied. Origin is recorded at the
creation site, which remains necessary for methods before MakeMethod. -/
structure Objects (δ : Dispatch) where
  heaps : Nat → Heap
  origin : Nat → ObjectId → Origin
  steps : ∀ n, ∃ (α : Type) (action : Program α) (result : Outcome α),
    Runs δ (heaps n) action (heaps (n+1)) result

def Objects.newAt {δ} (t : Objects δ) (n : Nat) (o : ObjectId) (cell : Cell) :=
  (t.heaps n).objects o = none ∧ (t.heaps (n+1)).objects o = some cell

/-- Compare the supplied initial properties with the standard property
table in the very same realm. This comparison is before user mutation. -/
structure ForbiddenExtensions (p : Profile) (ext : Extensions) (δ : Dispatch)
    (t : Objects δ) (standard : Heap) (reference : LocaleAPI) (api : Option LocaleAPI)
    (locale : ObjectId → LocaleEntry → Value → List Value → Program Value) : Prop where
  syntaxRules : GrammarRestrictions ext
  creation : ∀ n o c, t.newAt n o c → creationAllowed (t.origin n o) c
  property : ∀ n o c, (t.heaps n).objects o = some c → c.callable = true →
    ((c.base.own (key "caller")).isSome = true ∨
      ∃ h' prop, Executes δ (t.heaps n) (.invoke o (.own (key "caller"))) h' (.ok (some prop))) →
    (∀ old, standard.objects o = some old → old.base.own (key "caller") = none) →
    CallerExtension δ t.heaps n o
  locales : localeAllowed δ p.realm reference api locale
  localeCalls : ∀ stack fn (c : Cell) (entry : LocaleEntry) recv args, c.flavor = .builtin entry.code →
    c.realm = some p.realm →
    δ.body stack fn c (.call recv args) = some
      (withContext {realm := p.realm, function := some fn}
        (exposeThrow p.realm (locale fn entry recv args)))

/-- LocalTime has an integral Number result. In particular a host
offset cannot turn a valid time value into infinity. The complete
ToDateString rendering, including the implementation's optional zone
name, must also be a value of the String type. -/
structure DateHost (r : Realm) : Prop where
  integral : ∀ t : Date.Time, (TimeZone.localTime r.timeZone (.ofInt t.val)).isIntegral = true
  string : ∀ t : Date.Time, (LocalDateFn.dateUnits r.timeZone (.ofInt t.val)
    (r.timeZoneName (.ofInt t.val))).length < 2^53

/-- The parts of the conformance relation for which this library has
concrete runtime interfaces. The internationalization reference is a
parameter, and no implementation is declared conforming by definition. -/
structure Obligations (p : Profile) (ext : Extensions) (δ : Dispatch)
    (reader : SourceReader) (before standard : Heap) (t : Objects δ)
    (last : Nat) (reference : LocaleAPI) (api : Option LocaleAPI)
    (locale : ObjectId → LocaleEntry → Value → List Value → Program Value) : Prop where
  source : SourceAgreement reader
  dates : DateHost p.realm
  start : t.heaps 0 = before
  standardRealm : Runs p.dispatch before
    (initializeHostDefinedRealm p.realm {p.hooks with addProperties := fun _ => pure ()}
      p.proto p.accessors p.oldDate) standard (.ok ())
  installation : Installation p ext δ api before (t.heaps last)
  additional : ∀ o c, standard.objects o = some c →
    ∃ d, (t.heaps last).objects o = some d ∧ ExtendsObject c d
  restrictions : ForbiddenExtensions p ext δ t standard reference api locale

end Ecma262.Runtime.Conformance
