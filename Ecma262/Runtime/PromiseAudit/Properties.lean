module

public import Ecma262.Runtime.PromiseAudit.Installation

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open StandardObjects RealmLayout

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {h g before : Heap} {i : Nat} {opts : Options}

structure Resolved (r : Realm) (h g : Heap) : Prop where
  intrinsic : Intrinsic.Promise.get r = r.promiseConstructor
  protoId : Extra.promiseProto.get r = r.promiseProto
  global : own g r.globalObject (key "Promise") =
    some (Attributes.data {} (.object r.promiseConstructor))
  function : FunctionAt r h r.promiseConstructor ⟨lit "Promise",none⟩ 1 r.functionProto true false
  link : pointsTo h r.promiseConstructor (key "prototype") r.promiseProto
  back : pointsTo h r.promiseProto (key "constructor") r.promiseConstructor

theorem resolve {receiver : ObjectId} (post : InitialState r before h g receiver opts) :
    Resolved r h g := by
  have exposed (access : SharedAccess) : Intrinsic.Promise ∈ access.bindings := by
    unfold SharedAccess.bindings; split <;> decide
  have found := post.globalBindings.2.2.2.2.2.2.1 .Promise
    (List.mem_append_left _ (List.mem_append_right _ (exposed opts.shared)))
  have fn := post.functions.1 .Promise (List.mem_append_left _ (exposed .concurrent))
  have pair : (r.promiseConstructor,r.promiseProto) ∈ prototypePairs r := by
    repeat' apply List.mem_append_left
    simp only [List.mem_cons,List.not_mem_nil,or_true,or_false]
  obtain ⟨forward,back⟩ := post.prototypes.2.1 _ pair
  refine ⟨rfl,rfl,found,fn,forward,back ?_ (.inl ?_)⟩
  · intro eq; cases post.intrinsicIds.1 .Promise .Iterator eq
  · intro eq; cases post.intrinsicIds.1 .Promise .WeakRef eq

theorem from_report (empty : ∀ o, before.objects o = none)
    (injective : ∀ i j, Intrinsic.get r i = Intrinsic.get r j → i = j)
    (report : RealmAudit.report r h g opts = RealmAudit.expected r opts) :
    Resolved r h g := resolve (RealmAudit.report_sound empty injective report)

def getter (r : Realm) :=
  builtFunction r .species r.functionProto 0 (lit "get [Symbol.species]") (lit "get [Symbol.species]")

theorem Installed.getterAt (live : Installed r h i) : h.objects ⟨i+8⟩ = some (getter r) :=
  live.methods _ _ _ _ (.tail _ (.tail _ (.tail _ (.head _))))

structure Properties (r : Realm) (h : Heap) (i : Nat) : Prop where
  name : own h r.promiseConstructor (key "name") = some (metadata (.string (lit "Promise")))
  length : own h r.promiseConstructor lengthKey = some (metadata (.number (.ofInt 1)))
  link : own h r.promiseConstructor (key "prototype") =
    some (constant.data (.object r.promiseProto))
  back : own h r.promiseProto (key "constructor") =
    some (Attributes.data {} (.object r.promiseConstructor))
  tag : own h r.promiseProto (.sym r.tagSymbol) =
    some ⟨.data (.string (lit "Promise")) false,false,true⟩
  species : own h r.promiseConstructor (.sym r.speciesSymbol) =
    some ⟨.accessor (some ⟨i+8⟩) none,false,true⟩
  getterName : own h ⟨i+8⟩ (key "name") = some (metadata (.string (lit "get [Symbol.species]")))
  getterLength : own h ⟨i+8⟩ lengthKey = some (metadata (.number (.ofInt 0)))
  function : ∃ c, h.objects r.promiseConstructor = some c ∧ c.flavor = .builtin .promiseCtor ∧
    c.base.prototype = some r.functionProto ∧ c.realm = some r ∧ c.callable = true ∧
    c.constructor = true ∧ c.hasPromiseState = false
  ordinary : ∃ c, h.objects r.promiseProto = some c ∧ c.flavor = .ordinary ∧
    c.base.prototype = some r.objectProto ∧ c.base.extensible = true ∧
    c.typedArray = none ∧ c.hasPromiseState = false
  access : ∃ c, h.objects ⟨i+8⟩ = some c ∧ c.flavor = .builtin .species ∧ c.realm = some r ∧
    c.callable = true ∧ c.constructor = false

theorem Installed.properties (live : Installed r h i) : Properties r h i := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨_,live.ctor,?_⟩,⟨_,live.proto,?_⟩,⟨_,live.getterAt,?_⟩⟩
  all_goals try simp only [own,live.ctor,live.proto,live.getterAt,Option.bind_some]
  all_goals repeat' first | exact rfl | constructor
  all_goals simp only [inherited,linked,RealmStages.data,RealmStages.accessorCell,Ordinary.put,ite_true]

theorem Properties.not_instances (props : Properties r h i) (δ : Dispatch) :
    Runs δ h (isPromise (.object r.promiseProto)) h (.ok false) ∧
    Runs δ h (isPromise (.object r.promiseConstructor)) h (.ok false) := by
  have absent {o : ObjectId} {cell : Cell} (live : h.objects o = some cell)
      (eq : cell.hasPromiseState = false) : Runs δ h (isPromise (.object o)) h (.ok false) := by
    rw [←eq]
    exact .step (.read live) .done
  obtain ⟨_,p,_,_,_,_,pe⟩ := props.ordinary
  obtain ⟨_,c,_,_,_,_,_,ce⟩ := props.function
  exact ⟨absent p pe,absent c ce⟩

theorem Properties.dispatch (props : Properties r h i) (caller : Realm)
    (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (stack : ContextStack) (m : Method α) :
    ∃ c, h.objects r.promiseProto = some c ∧
    (ecmaDispatch caller opts host policy).body stack r.promiseProto c m =
      ordinaryBody r.promiseProto c m := by
  obtain ⟨c,p,flavor,_,_,typed,_⟩ := props.ordinary
  exact ⟨_,p,RegExpInstances.ecma _ _ _ _ _ _ _ _ flavor typed⟩

end Ecma262.Runtime.PromiseAudit
