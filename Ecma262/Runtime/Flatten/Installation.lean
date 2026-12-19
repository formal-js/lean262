module

public import Ecma262.Runtime.StandardConstructors.Generic.Complete
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.ProxyAudit.Access

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Flatten
open StandardObjects StandardConstructors.Generic WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Link (r : Realm) (h : Heap) (label : JSString) (arity : Nat) (code : Builtin) (fn : ObjectId) :=
  own h r.arrayProto (.str label) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn code label arity false

structure Installed (r : Realm) (h : Heap) : Prop where
  array : ∃ c, h.objects r.arrayProto = some c ∧ c.flavor = .array ∧ c.typedArray = none ∧
    c.base.prototype = some r.objectProto ∧ c.base.own lengthKey =
      some ⟨.data (.number .zero) true,false,false⟩
  methods : ∀ label n code, (label,n,code) ∈ catalog → ∃ fn, Link r h label n code fn
  alias : own h r.arrayProto (.sym r.iteratorSymbol) = some (Attributes.data {} (.object r.arrayValues)) ∧
    own h r.arrayProto (key "values") = some (Attributes.data {} (.object r.arrayValues))

private def matchesCode : Builtin → Flavor → Bool
  | .array a, .builtin (.array b) => decide (a = b)
  | .arrayIter .key, .builtin (.arrayIter .key) => true
  | .arrayIter .value, .builtin (.arrayIter .value) => true
  | .arrayIter .pair, .builtin (.arrayIter .pair) => true
  | .sort false a, .builtin (.sort false b) => decide (a = b)
  | .arrayToString, .builtin .arrayToString => true
  | _,_ => false

private theorem exactCode (good : matchesCode op flavor = true) : flavor = .builtin op := by
  unfold matchesCode at good
  split at good <;> first | contradiction | rfl | (rw [decide_eq_true_eq] at good; rw [good])

private def member (r : Realm) (h : Heap) (row : JSString × Nat × Builtin) : Bool :=
  let (name,n,op) := row
  match own h r.arrayProto (.str name) with
  | some ⟨.data (.object fn) true,false,true⟩ =>
    (h.objects fn).any fun c =>
      matchesCode op c.flavor && decide (c.callable = true ∧
        c.constructor = false ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some (metadata (.string name)) ∧
        c.base.own lengthKey = some (metadata (.number (.ofInt n))))
  | _ => false

def verify (r : Realm) (h : Heap) :=
  ((h.objects r.arrayProto).any fun c =>
    match c.flavor with
    | .array => decide (c.typedArray.isNone = true ∧ c.base.prototype = some r.objectProto ∧
        c.base.own lengthKey = some ⟨.data (.number .zero) true,false,false⟩)
    | _ => false) &&
  catalog.all (member r h) &&
  decide (own h r.arrayProto (.sym r.iteratorSymbol) = some (Attributes.data {} (.object r.arrayValues)) ∧
    own h r.arrayProto (key "values") = some (Attributes.data {} (.object r.arrayValues)))

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) : Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨c,found,test⟩,all⟩,alias⟩ := ok
  refine ⟨?_,?_,alias⟩
  · split at test <;> try contradiction
    simp only [decide_eq_true_eq,Option.isNone_iff_eq_none] at test
    exact ⟨c,found,by assumption,test⟩
  intro label n code listed
  have pass := List.all_eq_true.mp all _ listed
  simp only [member] at pass
  split at pass <;> try contradiction
  rename_i fn link
  simp only [Option.any_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at pass
  obtain ⟨f,seen,op,callable,rest⟩ := pass
  exact ⟨_,link,f,seen,owners _ _ seen callable,exactCode op,callable,rest⟩

def publicCall (r : Realm) (label : JSString) (recv : Value) (args : List Value) : Program Value := do
  let f ← get r.arrayProto (.str label)
  call f recv args

theorem Installed.dispatch (installed : Installed r h) (link : Link r h label n op fn) :
    Runs (ecmaDispatch initial opts host policy) h (publicCall r label recv args) final out ↔
      Runs (ecmaDispatch initial opts host policy) h (wrap r fn (builtinCall r fn op recv args opts)) final out := by
  let δ := ecmaDispatch initial opts host policy
  obtain ⟨c,found,flavor,plain,_⟩ := installed.array
  obtain ⟨desc,entry⟩ := link
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  have read : TemplateAudit.Exact δ h (get r.arrayProto (.str label)) h (.object fn) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,arrayBody,ordinaryBody]
  change Runs _ _ (Program.bind (get r.arrayProto (.str label)) (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read,entry.call_iff]

end Ecma262.Runtime.Flatten
