module

public import Ecma262.Runtime.RegExpConstructorAudit.Prototype

@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords RegExpPublic
open WeakConstructors (enter)
open RegExpReplaceAudit (readKey)
open RegExpInstances (Parsed afterAlloc afterInit install allocated reset)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h : Heap} {fn obj : ObjectId} {v : Value}
    {k : Key} {recv : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem prototype_data (ins : Installed r h)
    (data : StandardObjects.own h r.regExpProto k =
      some (StandardObjects.Attributes.data {} v)) :
    readKey dispatch r.regExpProto k h = success v h := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.prototype
  simp only [StandardObjects.own,found,Option.bind_some,StandardObjects.Attributes.data] at data
  have exact : TemplateAudit.Exact dispatch h (get r.regExpProto k) h v := by
    apply ProxyAudit.exact_data found _ data
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  unfold readKey
  rw [← run_invoke]
  exact funext fun f => funext fun out => propext (exact f out)

/-- The prototype has no matcher slot but inherits no responsibility
for the test: its own Symbol.match method makes it RegExp-like. -/
theorem identify_proto (ins : Installed r h) (web : r.options.web.enabled = false) :
    identify dispatch r (.object r.regExpProto) h = success true h := by
  obtain ⟨fn,link⟩ := ins.members .matchOne rfl
  have getter := prototype_data (initial := initial) (opts := opts) (host := host)
    (policy := policy) (k := .sym r.matchSymbol) (v := .object fn) ins link.1
  simp only [identify,SubstitutionAudit.regexp,readKey] at *
  rw [then_at getter]
  simp [Value.toBoolean,web]

theorem shortcut {δ : Dispatch} (yes : identify δ r (.object obj) h = success true h)
    (same : readKey δ obj (key "constructor") h = success (.object r.regExpConstructor) h) :
    called δ r [.object obj] h = success (.object obj) h := by
  change followed (constructor δ r r.regExpConstructor none (.object obj) .undefined)
    (fun o => success (Value.object o)) h = _
  apply then_at (x := obj)
  rw [constructor,then_at yes]
  simp only [Option.isNone_none,Bool.true_and,beq_self_eq_true,ite_true,
    ArgumentAudit.expectObject,followed_success,then_at same]

theorem shortcut_proto (ins : Installed r h) (web : r.options.web.enabled = false) :
    TemplateAudit.Exact dispatch h
      (call (.object r.regExpConstructor) recv [.object r.regExpProto]) h
      (.object r.regExpProto) := by
  have entered := enter_installed ins r.regExpConstructor
  have same := prototype_data (initial := initial) (opts := opts) (host := host)
    (policy := policy) entered ins.backward
  have result := shortcut (identify_proto entered web) same
  intro z out
  rw [call_iff ins]
  have eq := observe_at (fn := r.regExpConstructor) (r := r) (h := h) result
  have actual := congrFun (congrFun eq z) out
  cases out <;> exact Iff.of_eq actual

theorem inputs_proto (ins : Installed r h) :
    inputs dispatch (.object r.regExpProto) .undefined true h =
      success (.string (lit "(?:)"),.string JSString.empty) h := by
  obtain ⟨c,found,_,_,_,_,no,_⟩ := ins.prototype
  have a := source_proto (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  have b := flags_proto (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  simp only [inputs,object_at found,no,Bool.false_eq_true,ite_false,ite_true,then_at a,
    beq_self_eq_true,then_at b]

def built (h : Heap) (r : Realm) (o proto : ObjectId) (src mods : JSString)
    (tree : Grammar.Node) : Heap :=
  afterInit (afterAlloc h o proto) o (install (allocated proto) r src mods tree) true

theorem properties (h : Heap) (r : Realm) (o proto : ObjectId) (src mods : JSString)
    (tree : Grammar.Node) :
    ∃ c, (built h r o proto src mods tree).objects o = some c ∧
    c.base.prototype = some proto ∧ c.base.extensible = true ∧ c.flavor = .ordinary ∧
    c.undefinedSlots = [] ∧ c.regExp = some ⟨src,mods,tree,r.browser⟩ ∧
    c.base.order = [RegExpInstances.indexKey] ∧
    c.base.own RegExpInstances.indexKey = some (RegExpInstances.index (.number .zero) true) :=
  ⟨_, Heap.get_set _ _ _,RegExpInstances.reset_shape proto r src mods tree⟩

/-- For construction, read the prototype source and flags via the actual
accessors before asking the possibly foreign subclass for its prototype. -/
theorem new_proto (ins : Installed r h) (web : r.options.web.enabled = false)
    {nt proto fresh : ObjectId} {mid : Heap} {tree : Grammar.Node}
    (selected : prototype dispatch r nt (enter h r r.regExpConstructor) mid (.ok proto))
    (free : mid.objects fresh = none)
    (parsed : Parsed r (lit "(?:)") JSString.empty (some tree)) :
    Runs dispatch h (Runtime.construct r.regExpConstructor [.object r.regExpProto] (some nt))
      {built mid r fresh proto (lit "(?:)") JSString.empty tree with contexts := h.contexts}
      (.ok fresh) := by
  have current := enter_installed ins r.regExpConstructor
  rw [construct_iff ins]
  refine ⟨_,?_,rfl⟩
  have first := identify_proto (initial := initial) (opts := opts) (host := host)
    (policy := policy) current web
  have second := inputs_proto (initial := initial) (opts := opts) (host := host)
    (policy := policy) current
  change followed (identify dispatch r (.object r.regExpProto))
    (create dispatch r nt (.object r.regExpProto) .undefined) _ _ _
  rw [then_at first,create,then_at second]
  refine .inl ⟨_,fresh,.inl ⟨_,_,selected,fresh,free,rfl,rfl⟩,?_⟩
  simp only [← run_initialise]
  exact RegExpInstances.initialize_run (writable := true) (old := .undefined)
    (RegExpInstances.ecma initial opts host policy) .done .done rfl parsed
    (Heap.get_set _ _ (allocated proto)) rfl rfl rfl

end Ecma262.Runtime.RegExpConstructorAudit
