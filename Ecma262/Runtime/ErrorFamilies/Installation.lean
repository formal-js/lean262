module

public import Ecma262.Runtime.ErrorFamilies.Layout
public import Ecma262.Runtime.RegExpInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open RealmLayout RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

/-- Exact cells at the installation checkpoint, including both methods
added to the base family after the common linking pass. -/
def ctor (r : Realm) (k : ErrorKind) (i : Nat) :=
  if k = .base then methodsCell (linkedCtor r .base) i errorStatics else linkedCtor r k

def proto (r : Realm) (k : ErrorKind) (i : Nat) :=
  if k = .base then methodsCell (linkedProto r .base) (i+1) errorMethods else linkedProto r k

structure Installed (r : Realm) (h : Heap) (k : ErrorKind) (i : Nat) : Prop where
  constructorAt : h.objects (r.errorConstructor k) = some (ctor r k i)
  prototypeAt : h.objects (r.errorProto k) = some (proto r k i)

private theorem low (p : Policies) (base i : Nat) (high : base + 129 ≤ i) (k : ErrorKind) :
    let r := realm p base
    (r.errorConstructor k).id < i ∧ (r.errorProto k).id < i := by
  intro r
  rw [←(ids r k).1,←(ids r k).2.1]
  exact ⟨Nat.lt_of_lt_of_le (assigned p base (.intrinsic (intrinsic k))).2 high,
    Nat.lt_of_lt_of_le (assigned p base (.extra (prototype k))).2 high⟩

theorem installed (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (k : ErrorKind) :
    let r := realm p base
    Installed r (throughErrors r h i) k i := by
  intro r
  have links := prepared_links p base h k (listed k)
  obtain ⟨c,b⟩ := low p base i high k
  by_cases eq : k = .base
  · subst k
    have apart := (separate p base .base .base).2.2
    have baseProto : (withStatic r (preparedErrors r h) i).objects (r.errorProto .base) =
        some (linkedProto r .base) :=
      (methods_outside _ _ _ _ _ _ _ (Ne.symm apart) (.inl b)).trans links.2
    exact ⟨(methods_outside _ _ _ _ _ _ _ apart (.inl (Nat.lt_succ_of_lt c))).trans
      (methods_target _ _ _ _ _ _ links.1),methods_target _ _ _ _ _ _ baseProto⟩
  · have diff := separate p base k .base
    have reverse := separate p base .base k
    have clean (o : ObjectId) (early : o.id < i) (left : o ≠ r.errorConstructor .base)
        (right : o ≠ r.errorProto .base) :
        (throughErrors r h i).objects o = (preparedErrors r h).objects o := by
      unfold throughErrors withMethods withStatic
      rw [methods_outside _ _ _ _ _ _ _ right (.inl (Nat.lt_succ_of_lt early)),
        methods_outside _ _ _ _ _ _ _ left (.inl early)]
    constructor
    · rw [ctor,ite_eq_right eq,clean _ c (mt diff.1.mp eq) diff.2.2]
      exact links.1
    · rw [proto,ite_eq_right eq,clean _ b (Ne.symm reverse.2.2) (mt diff.2.1.mp eq)]
      exact links.2

/-- The two additional objects have the specified identities, names,
arities and executable builtin codes. -/
theorem base_methods (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) :
    let r := realm p base
    let after := throughErrors r h i
    own after (r.errorConstructor .base) (key "isError") =
        some (Attributes.data {} (.object ⟨i⟩)) ∧
    after.objects ⟨i⟩ = some (builtFunction r .errorIsError r.functionProto 1
      (lit "isError") (lit "isError")) ∧
    own after (r.errorProto .base) (key "toString") =
        some (Attributes.data {} (.object ⟨i+1⟩)) ∧
    after.objects ⟨i+1⟩ = some (builtFunction r .errorString r.functionProto 0
      (lit "toString") (lit "toString")) := by
  intro r after
  obtain ⟨c,b⟩ := low p base i high .base
  have links := installed p base h i high .base
  have stat := methods_observed r (preparedErrors r h) _ (linkedCtor r .base) i
    errorStatics (by decide) c 0 (lit "isError") 1 .errorIsError rfl
  have meth := methods_observed r (withStatic r (preparedErrors r h) i) _ (linkedProto r .base)
    (i+1) errorMethods (by decide) (Nat.lt_succ_of_lt b) 0 (lit "toString") 0 .errorString rfl
  have ne : (⟨i⟩ : ObjectId) ≠ r.errorProto .base := by
    intro eq
    exact Nat.ne_of_lt b (congrArg ObjectId.id eq.symm)
  refine ⟨?_,?_,?_,meth.2⟩
  · rw [own,links.constructorAt]; exact stat.1
  · exact (methods_outside r (withStatic r (preparedErrors r h) i) (r.errorProto .base) (linkedProto r .base)
      (i+1) errorMethods ⟨i⟩ ne (.inl (Nat.lt_succ_self _))).trans stat.2
  · rw [own,links.prototypeAt]; exact meth.1

variable {r : Realm} {h : Heap} {k : ErrorKind} {i : Nat}

theorem Installed.native (live : Installed r h n.error i) :
    NativeErrors.Installed r h n := by
  obtain ⟨a,b⟩ := live
  rw [←n.constructor] at a
  rw [←n.proto] at b
  have diff : n.error ≠ .base := by cases n <;> decide
  rw [ctor,ite_eq_right diff] at a
  rw [proto,ite_eq_right diff] at b
  exact ⟨a,b⟩

theorem Installed.functionAt (live : Installed r h k i)
    (different : r.errorConstructor k ≠ r.throwTypeError) :
    FunctionAt r h (r.errorConstructor k) ⟨k.name,none⟩ k.arity (ctorParent r k) true false := by
  refine ⟨_,live.constructorAt,?_⟩
  unfold BuiltinFunctionObject
  rw [decide_eq_true different]
  refine ⟨.errorCtor k,k.name,k.name,?_,?_,?_,⟨rfl,.inl rfl⟩,
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_,by intro;contradiction⟩
  all_goals rcases k with _|_|f|_|_ <;> try cases f
  all_goals rfl

theorem functionAt (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (k : ErrorKind) :
    let r := realm p base
    FunctionAt r (throughErrors r h i) (r.errorConstructor k) ⟨k.name,none⟩ k.arity
      (ctorParent r k) true false := by
  intro r
  apply (installed p base h i high k).functionAt
  rw [←(ids r k).1]
  intro same
  have bad := intrinsic_injective p base (intrinsic k) .ThrowTypeError same
  rcases k with _|_|f|_|_ <;> try cases f
  all_goals contradiction

/-- Every attribute bit is stated separately from the abstract links
postcondition. Neither the constructor nor the prototype is an instance. -/
structure Properties (r : Realm) (h : Heap) (k : ErrorKind) : Prop where
  name : own h (r.errorConstructor k) (key "name") = some (metadata (.string k.name))
  arity : own h (r.errorConstructor k) lengthKey =
    some (metadata (.number (Number.ofInt k.arity)))
  link : own h (r.errorConstructor k) (key "prototype") =
    some (constant.data (.object (r.errorProto k)))
  back : own h (r.errorProto k) (key "constructor") =
    some (Attributes.data {} (.object (r.errorConstructor k)))
  empty : own h (r.errorProto k) (key "message") =
    some (Attributes.data {} (.string JSString.empty))
  label : own h (r.errorProto k) (key "name") = some (Attributes.data {} (.string k.name))
  function : ∃ c, h.objects (r.errorConstructor k) = some c ∧ c.flavor = .builtin (.errorCtor k) ∧
    c.base.prototype = some (ctorParent r k) ∧ c.realm = some r ∧
    c.callable = true ∧ c.constructor = true ∧ c.hasErrorData = false
  ordinary : ∃ c, h.objects (r.errorProto k) = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some (protoParent r k) ∧
    c.base.extensible = true ∧ c.hasErrorData = false

theorem Installed.properties (live : Installed r h k i) : Properties r h k := by
  refine ⟨?_,?_,?_,?_,?_,?_,⟨_,live.constructorAt,?_⟩,⟨_,live.prototypeAt,?_⟩⟩
  all_goals try simp only [own,live.constructorAt,live.prototypeAt,Option.bind_some]
  all_goals cases k <;> repeat' first | exact rfl | constructor

theorem Properties.not_instances (props : Properties r h k) (δ : Dispatch) :
    Runs δ h (isError (.object (r.errorProto k))) h (.ok false) ∧
    Runs δ h (isError (.object (r.errorConstructor k))) h (.ok false) := by
  obtain ⟨_,p,_,_,_,_,pe⟩ := props.ordinary
  obtain ⟨_,c,_,_,_,_,_,ce⟩ := props.function
  exact ⟨pe ▸ Instances.error_test p,ce ▸ Instances.error_test c⟩

theorem Properties.dispatch (props : Properties r h k) (caller : Realm)
    (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (stack : ContextStack) (m : Method α) :
    ∃ c, h.objects (r.errorProto k) = some c ∧
    (ecmaDispatch caller opts host policy).body stack (r.errorProto k) c m =
      ordinaryBody (r.errorProto k) c m := by
  obtain ⟨c,p,flavor,typed,_⟩ := props.ordinary
  exact ⟨_,p,RegExpInstances.ecma _ _ _ _ _ _ _ _ flavor typed⟩

end Ecma262.Runtime.ErrorFamilies
