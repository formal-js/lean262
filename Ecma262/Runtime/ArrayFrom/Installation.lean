module

public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.StandardConstructors.Family

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open StandardObjects
open WeakConstructors (Entry enter wrap)

inductive Method
  | fromItems | fromAsync | isArray | ofItems
  deriving DecidableEq

def methods : List Method := [.fromItems,.fromAsync,.isArray,.ofItems]

def Method.label : Method → JSString
  | .fromItems => lit "from"
  | .fromAsync => lit "fromAsync"
  | .isArray => lit "isArray"
  | .ofItems => lit "of"

def Method.arity : Method → Nat
  | .ofItems => 0
  | _ => 1

def Method.code : Method → Builtin
  | .fromItems => .arrayFrom
  | .fromAsync => .arrayFromAsync
  | .isArray => .arrayIsArray
  | .ofItems => .arrayOf

def Link (r : Realm) (h : Heap) (op : Method) (fn : ObjectId) :=
  own h r.arrayConstructor (.str op.label) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn op.code op.label op.arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : StandardConstructors.Installed r h .array
  methods : ∀ op, ∃ fn, Link r h op fn

private def identify : Flavor → Option Method
  | .builtin .arrayFrom => some .fromItems
  | .builtin .arrayFromAsync => some .fromAsync
  | .builtin .arrayIsArray => some .isArray
  | .builtin .arrayOf => some .ofItems
  | _ => none

private theorem code_exact (ok : identify f = some op) : f = .builtin op.code := by
  unfold identify at ok
  split at ok <;> cases ok <;> rfl

private def member (r : Realm) (h : Heap) (op : Method) : Bool :=
  match own h r.arrayConstructor (.str op.label) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      decide (identify c.flavor = some op ∧ c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string op.label)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt op.arity))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  StandardConstructors.test r h && methods.all (member r h)

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  obtain ⟨ctor,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨StandardConstructors.installed owners ctor .array,?_⟩
  intro op
  have checked := List.all_eq_true.mp all op (by cases op <;> decide)
  simp only [member] at checked
  split at checked <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨f,seen,code,callable,rest⟩ := checked
  exact ⟨_,link,f,seen,owners _ _ seen callable,code_exact code,callable,rest⟩

def publicCall (r : Realm) (label : JSString) (recv : Value) (args : List Value) : Program Value := do
  let fn ← get r.arrayConstructor (.str label)
  call fn recv args

variable {op : Method}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem Installed.dispatch (ins : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op.label recv args) final out ↔
    Runs dispatch h (wrap r fn (builtinCall r fn op.code recv args opts)) final out := by
  obtain ⟨c,found,flavor,_⟩ := ins.ctor.function
  change h.objects r.arrayConstructor = some c at found
  obtain ⟨desc,entry⟩ := link
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  have read : TemplateAudit.Exact dispatch h (get r.arrayConstructor (.str op.label)) h (.object fn) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  change Runs _ _ (Program.bind (get r.arrayConstructor (.str op.label)) (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read,entry.call_iff]

theorem observed {sem : Effect Value} (ins : Installed r h) (link : Link r h op fn)
    (body : run dispatch (builtinCall r fn op.code recv args opts) = sem) :
    Runs dispatch h (publicCall r op.label recv args) final out ↔
      ArrayPublic.observe r fn sem h final out := by
  rw [ins.dispatch link,wrap,GlobalAudit.restored,← body]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

end Ecma262.Runtime.ArrayFrom
