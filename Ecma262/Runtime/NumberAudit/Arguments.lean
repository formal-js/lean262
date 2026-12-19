module

public import Ecma262.Runtime.NumberAudit.Dispatch

@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open NumberFormat ReferenceRecords
open WeakConstructors (Entry enter wrap)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number} {m : Magnitude}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {o f : ObjectId} {c : Cell}

def converted (r : Realm) : Value → Effect Number
  | .number n => success n
  | .undefined => success .nan
  | .null => success .zero
  | .boolean b => success (if b then .one else .zero)
  | .string s => success (NumericText.stringToNumber r.options.roundUp s)
  | .symbol _ | .bigint _ | .object _ => failure .typeError

theorem converted_primitive (p : Primitive) :
    coercion δ (numberOf r.options p) = converted r p.val := by
  rcases p with ⟨(_|_|_|_|_|_|_|_),proof⟩ <;> first | rfl | exact False.elim (proof rfl)

/-- An ordinary conversion attempt. Fall back on a non-callable property
or an object result. A thrown getter, call, or conversion is terminal. -/
def attempt (δ : Dispatch) (r : Realm) (o : ObjectId) (key : Key) (next : Effect Number) :=
  followed (method δ o (.get key (.object o))) fun value =>
    match value with
    | .object fn =>
      followed (objectSlot fn) fun cell =>
        if cell.callable then
          followed (method δ fn (.call (.object o) [])) fun result =>
            if result.kind = .object then next else converted r result
        else next
    | _ => next

def ordinary (δ : Dispatch) (r : Realm) (o : ObjectId) :=
  attempt δ r o valueOfKey (attempt δ r o toStringKey (failure .typeError))

/-- GetMethod(@@toPrimitive) has different fallback rules from ordinary
conversion. In particular an object result is immediately a TypeError. -/
def object (δ : Dispatch) (r : Realm) (o : ObjectId) :=
  followed (method δ o (.get (.sym r.options.toPrimitiveSymbol) (.object o))) fun value =>
    match value with
    | .undefined | .null => ordinary δ r o
    | .object fn =>
      followed (objectSlot fn) fun cell =>
        if cell.callable then
          followed (method δ fn (.call (.object o) [.string Hint.number.text])) (converted r)
        else failure .typeError
    | _ => failure .typeError

theorem ordinary_step (key : Key) (rest : List Key) :
    coercion δ (Eval.bind (tryMethods o (key :: rest)) (numberOf r.options)) =
      attempt δ r o key (coercion δ (Eval.bind (tryMethods o rest) (numberOf r.options))) := by
  simp only [tryMethods,Bind.bind,Eval.bind,coercion,attempt]
  congr 1
  funext val
  cases val <;> try rfl
  simp only [Eval.bind,coercion]
  congr 1
  funext cell
  cases h : cell.callable
  · rfl
  simp only [ite_true,Eval.bind,coercion]
  congr 1
  funext result
  cases result <;> rfl

theorem fallback_order :
    coercion δ (Eval.bind (ordinaryToPrimitive o .number) (numberOf r.options)) = ordinary δ r o := by
  unfold ordinaryToPrimitive ordinary
  rw [ordinary_step,ordinary_step]
  rfl

theorem object_conversion :
    coercion δ (toNumber r.options (.object o)) = object δ r o := by
  simp only [toNumber,toPrimitive,Bind.bind,Eval.bind,coercion,object]
  congr 1
  funext val
  cases val <;> first | rfl | exact fallback_order | skip
  simp only [Eval.bind,coercion]
  congr 1
  funext cell
  cases h : cell.callable
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true,ite_false,ite_true,Eval.bind,coercion]
  congr 1
  funext result
  cases result <;> rfl

def consumes : Method → Value → Bool
  | .locale, _ | .value, _ => false
  | .precision, .undefined | .string, .undefined => false
  | _, _ => true

theorem argument_rule :
    argumentStep δ r arg op =
      if consumes op arg then
        match arg with
        | .object o => object δ r o
        | _ => converted r arg
      else success .nan := by
  cases op <;> cases arg <;> first | rfl | exact object_conversion

/-- An observable example of the argument rule. The getter and the method
run on successive heaps. There is no freshness or purity requirement on the
user function, nor a second inspection of the receiver after the call. -/
theorem exotic_number (get : Runs δ h (Runtime.get o (.sym r.options.toPrimitiveSymbol))
    mid (.ok (.object f))) (slot : mid.objects f = some c) (can : c.callable = true)
    (invoke : Runs δ mid (Runtime.invoke f (.call (.object o) [.string Hint.number.text])) final (.ok (.number y)))
    (used : consumes op (.object o) = true) :
    argumentStep δ r (.object o) op h final (.ok y) := by
  rw [argument_rule,ite_eq_left used]
  refine .inl ⟨_,.object f,Conventions.method_iff.mp get,?_⟩
  refine .inl ⟨_,c,⟨c,slot,rfl,rfl⟩,?_⟩
  simp only [can,ite_true]
  exact .inl ⟨_,.number y,Conventions.method_iff.mp invoke,rfl,rfl⟩

theorem exotic_throw (get : Runs δ h (Runtime.get o (.sym r.options.toPrimitiveSymbol))
    mid (.ok (.object f))) (slot : mid.objects f = some c) (can : c.callable = true)
    (invoke : Runs δ mid (Runtime.invoke f (.call (.object o) [.string Hint.number.text]))
      final (.error reason))
    (used : consumes op (.object o) = true) :
    argumentStep δ r (.object o) op h final (.error reason) := by
  rw [argument_rule,ite_eq_left used]
  refine .inl ⟨_,.object f,Conventions.method_iff.mp get,?_⟩
  refine .inl ⟨_,c,⟨c,slot,rfl,rfl⟩,?_⟩
  simp only [can,ite_true]
  exact .inr ⟨_,Conventions.method_iff.mp invoke,rfl⟩

/-- The pure argument and rendering branches need no assumptions about
availability of allocation identities. -/
theorem Installed.direct (installed : Installed r h) (brand : unboxed h recv x)
    (argStep : argumentStep dispatch r (argument args 0) op = ReferenceRecords.success y)
    (value : ∀ start, calculate r op x (argument args 0) y start start (.ok v)) :
    Runs dispatch h (publicCall r op recv args) h (.ok v) := by
  obtain ⟨f,link⟩ := installed.methods op
  have done_ := value (enter h r f)
  exact (installed.success link).mpr
    ⟨_,_,_,brand,by rw [argStep]; exact ⟨rfl,rfl⟩,(result.normal done_).1,done_,rfl⟩

theorem Installed.fail_conversion (installed : Installed r h) (brand : unboxed h recv x)
    (argStep : argumentStep dispatch r (argument args 0) op = failure .typeError)
    (space : h.objects err = none) :
    Runs dispatch h (publicCall r op recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨f,link⟩ := installed.methods op
  refine (installed.error link).mpr
    ⟨enter h r f,_,.fault .typeError,.inr ⟨_,brand,.inl ?_⟩,⟨_,space,rfl,rfl⟩,rfl⟩
  rw [argStep]
  exact ⟨rfl,rfl⟩

/-- User code can change the heap during conversion, including mutating
the prototype or its methods. The method already retrieved is still used. -/
theorem Installed.reentrant (installed : Installed r h) (link : Link r h op fn)
    (brand : unboxed h recv x) (used : consumes op (.object o) = true)
    (get : Runs dispatch (enter h r fn) (Runtime.get o (.sym r.options.toPrimitiveSymbol))
      mid (.ok (.object f))) (slot : mid.objects f = some c) (can : c.callable = true)
    (invoke : Runs dispatch mid (Runtime.invoke f (.call (.object o) [.string Hint.number.text]))
      final (.ok (.number y)))
    (answer : calculate r op x (.object o) y final final (.ok v)) :
    Runs dispatch h (publicCall r op recv (.object o :: args)) {final with contexts := h.contexts}
      (.ok v) :=
  (installed.success link).mpr ⟨_,_,_,brand,exotic_number get slot can invoke used,
    (result.normal answer).1,answer,rfl⟩

theorem Installed.callback_error (installed : Installed r h) (link : Link r h op fn)
    (brand : unboxed h recv x) (used : consumes op (.object o) = true)
    (get : Runs dispatch (enter h r fn) (Runtime.get o (.sym r.options.toPrimitiveSymbol))
      mid (.ok (.object f))) (slot : mid.objects f = some c) (can : c.callable = true)
    (invoke : Runs dispatch mid (Runtime.invoke f (.call (.object o) [.string Hint.number.text]))
      final (.error (.thrown v))) :
    Runs dispatch h (publicCall r op recv (.object o :: args)) {final with contexts := h.contexts}
      (.error (.thrown v)) :=
  installed.thrown link brand (exotic_throw get slot can invoke used)

end Ecma262.Runtime.NumberAudit
