module

public import Ecma262.Runtime.ArraySearch.Dense

@[expose] public section

namespace Ecma262.Runtime.ArraySearch
open ReferenceRecords
open OperatorsAudit (coercion run_coercion followed_assoc)
open NumberAudit (count)
open Flatten (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {z : Extended}
local notation "dispatch" => ecmaDispatch initial opts host policy

inductive Operation where
  | includes | indexOf | lastIndexOf | getAt | replaceAt
  deriving DecidableEq

def code : Operation → ArrayMethod
  | .includes => .includes
  | .indexOf => .indexOf
  | .lastIndexOf => .lastIndexOf
  | .getAt => .getAt
  | .replaceAt => .replaceAt

def label : Operation → JSString
  | .includes => lit "includes"
  | .indexOf => lit "indexOf"
  | .lastIndexOf => lit "lastIndexOf"
  | .getAt => lit "at"
  | .replaceAt => lit "with"

def arity : Operation → Nat
  | .replaceAt => 2
  | _ => 1

variable {op : Operation}
theorem listed (m : Operation) : (label m,arity m,code m) ∈ arrayMethods := by
  cases m <;> decide +kernel

def body (δ : Dispatch) (r : Realm) (op : Operation) (o : ObjectId) (len : Nat) (args : List Value) :=
  let x := argument args 0
  let y := argument args 1
  match op with
  | .includes => forward δ r o len .includes x y
  | .indexOf => forward δ r o len .strict x y
  | .lastIndexOf => backward δ r o len x args[1]?
  | .getAt => followed (normalize δ r x len) (pick δ o len)
  | .replaceAt => followed (normalize δ r x len) (replace δ r o len y)

def effect (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (obj,n) => body δ r op obj n args

theorem algorithm :
    run δ (arrayMethod r (code op) recv args) = effect δ r op recv args := by
  cases op with
  | includes => exact includes
  | indexOf => exact indexOf
  | lastIndexOf => exact lastIndexOf _
  | getAt => exact getAt
  | replaceAt => exact replaceAt

theorem public_iff (ins : Installed r h)
    (link : Link r h (label op) (arity op) (.array (code op)) fn) :
    Runs dispatch h (publicCall r (label op) recv args) final out ↔
      ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  ArrayPublic.method ins link algorithm

theorem public_methods (ins : Installed r h) (op : Operation) :
    ∃ fn, Link r h (label op) (arity op) (.array (code op)) fn ∧
      ∀ final out, Runs dispatch h (publicCall r (label op) recv args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  ArrayPublic.all_methods ins (listed op) algorithm

/-- This is a snapshot of the length. All subsequent operations use the
new heap. The array-like object need not be an Array, or even ordinary. -/
theorem effect_iff :
    effect δ r op recv args h final out ↔
      (∃ e, ArrayPublic.receiver δ r recv h final (.error e) ∧ out = .error e) ∨
      ∃ m o len, ArrayPublic.receiver δ r recv h m (.ok (o,len)) ∧ len < 2^53 ∧
        body δ r op o len args m final out := by
  constructor
  · rintro (⟨m,⟨obj,n⟩,snap,tail⟩|bad)
    · exact .inr ⟨_,_,_,snap,ArrayPublic.bound snap,tail⟩
    · exact .inl bad
  · rintro (bad|⟨_,_,_,snap,_,tail⟩)
    · exact .inr bad
    · exact .inl ⟨_,_,snap,tail⟩

theorem observed_ok (ins : Installed r h)
    (link : Link r h (label op) (arity op) (.array (code op)) fn) :
    Runs dispatch h (publicCall r (label op) recv args) final (.ok v) ↔
      ∃ mid obj len stop, ArrayPublic.receiver dispatch r recv (WeakConstructors.enter h r fn) mid
          (.ok (obj,len)) ∧ len < 2^53 ∧ body dispatch r op obj len args mid stop (.ok v) ∧
        final = {stop with contexts := h.contexts} := by
  rw [public_iff ins link,ArrayPublic.observe]
  simp only [effect_iff,reduceCtorEq,and_false,exists_false,false_or]
  constructor
  · rintro ⟨_,⟨_,_,_,a,b,c⟩,d⟩
    exact ⟨_,_,_,_,a,b,c,d⟩
  · rintro ⟨_,_,_,_,a,b,c,d⟩
    exact ⟨_,⟨_,_,_,a,b,c⟩,d⟩

theorem empty_search (kind : op ∈ [.includes,.indexOf,.lastIndexOf]) :
    body δ r op o 0 args =
    success (if op = .includes then .boolean false else ArrayFn.missingIndex) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl | rfl | rfl <;> rfl

/-- Explicitly supplied undefined is converted to 0, unlike an omitted
start in lastIndexOf, which begins at the very end. -/
theorem last_omitted (nonempty : len ≠ 0) :
    body δ r .lastIndexOf o len [search] = scan δ o .strict search (descending len) := by
  change backward δ r o len search none = _
  rw [backward,ite_eq_right nonempty]

theorem last_undefined (nonempty : len ≠ 0) :
    body δ r .lastIndexOf o len (search :: .undefined :: args) =
      scan δ o .strict search [0] := by
  change backward δ r o len search (some .undefined) = _
  simp only [backward,ite_eq_right nonempty]
  change followed (followed (success Number.nan) (fun n => success (absolute len (count n)))) _ = _
  rw [followed_success,followed_success]
  change scan δ o .strict search (descending (min len 1)) = _
  rw [Nat.min_eq_right (by omega : 1 ≤ len)]
  rfl


/-- Positional arguments for the explicit-index cases. Omission of
lastIndexOf's second argument is covered separately in last_omitted. -/
def supplied (op : Operation) (index payload : Value) (tail : List Value) :=
  match op with
  | .getAt | .replaceAt => index :: payload :: tail
  | _ => payload :: index :: tail

def consumes (op : Operation) (len : Nat) :=
  match op with
  | .getAt | .replaceAt => True
  | _ => len ≠ 0

def after (δ : Dispatch) (r : Realm) (op : Operation) (o : ObjectId)
    (len : Nat) (payload : Value) (z : Extended) :=
  match op with
  | .includes => scan δ o .includes payload (ascending len (z.clamp len))
  | .indexOf => scan δ o .strict payload (ascending len (z.clamp len))
  | .lastIndexOf => scan δ o .strict payload (descending (ArrayFn.reverseCount len z))
  | .getAt => pick δ o len z
  | .replaceAt => replace δ r o len payload z

theorem once (used : consumes op len) :
    body δ r op o len (supplied op arg value args) =
      followed (normalize δ r arg len) (after δ r op o len value) := by
  cases op <;> first | rfl | skip
  all_goals change len ≠ 0 at used
  all_goals simp only [body,forward,backward,ite_eq_right used]; rfl

theorem converted (ins : Installed r h)
    (link : Link r h (label op) (arity op) (.array (code op)) fn)
    (snap : ArrayPublic.receiver dispatch r recv (WeakConstructors.enter h r fn) mid (.ok (o,len)))
    (used : consumes op len) (action : coercion dispatch (toNumber r.options arg) mid stop (.ok y))
    (afterwards : after dispatch r op o len value (absolute len (count y)) stop last (.ok v)) :
    Runs dispatch h (publicCall r (label op) recv (supplied op arg value args))
      {last with contexts := h.contexts} (.ok v) := by
  refine (observed_ok ins link).mpr ⟨_,_,_,_,snap,ArrayPublic.bound snap,?_,rfl⟩
  rw [once used]
  exact .inl ⟨stop,_,.inl ⟨_,y,action,rfl,rfl⟩,afterwards⟩

/-- An actual abrupt @@toPrimitive call is propagated, including its
mutations and thrown value. Even at length zero at and with perform
this conversion. The other three methods instead use empty_search. -/
theorem callback_throw {obj f : ObjectId} {c : Cell} {m : Heap}
    (ins : Installed r h)
    (link : Link r h (label op) (arity op) (.array (code op)) fn)
    (snap : ArrayPublic.receiver dispatch r recv (WeakConstructors.enter h r fn) mid (.ok (o,len)))
    (used : consumes op len)
    (getter : Runs dispatch mid (get obj (.sym r.options.toPrimitiveSymbol)) m (.ok (.object f)))
    (found : m.objects f = some c) (callable : c.callable = true)
    (callback : Runs dispatch m (invoke f (.call (.object obj) [.string Hint.number.text]))
      final (.error (.thrown v))) :
    Runs dispatch h (publicCall r (label op) recv (supplied op (.object obj) value args))
      {final with contexts := h.contexts} (.error (.thrown v)) := by
  have bad : coercion dispatch (toNumber r.options (.object obj)) mid final (.error (.thrown v)) :=
    by
      rw [NumberAudit.object_conversion]
      refine .inl ⟨m,.object f,Conventions.method_iff.mp getter,?_⟩
      refine .inl ⟨m,c,⟨c,found,rfl,rfl⟩,?_⟩
      simp only [callable,ite_true]
      exact .inr ⟨_,Conventions.method_iff.mp callback,rfl⟩
  apply (public_iff ins link).mpr
  refine ⟨final,final,.thrown v,.inl ⟨_,_,snap,?_⟩,⟨rfl,rfl⟩,rfl⟩
  simp only [once used]
  exact .inr ⟨_,.inr ⟨_,bad,rfl⟩,rfl⟩

theorem with_range (ins : Installed r h)
    (link : Link r h (label .replaceAt) 2 (.array .replaceAt) fn)
    (snap : ArrayPublic.receiver dispatch r recv (WeakConstructors.enter h r fn) mid (.ok (o,len)))
    (step : normalize dispatch r (argument args 0) len mid final (.ok z))
    (bad : (¬∃ j : Nat, z = .finite j ∧ j < len) ∨ 2^32 ≤ len)
    (space : final.objects err = none) :
    Runs dispatch h (publicCall r (label .replaceAt) recv args)
      {final.set err (errorCell (r.errorProto (.native .rangeError))) with contexts := h.contexts}
      (.error (.thrown (.object err))) := by
  apply (public_iff (op := .replaceAt) ins link).mpr
  refine ⟨final,_,.fault .rangeError,.inl ⟨_,_,snap,?_⟩,⟨_,space,rfl,rfl⟩,rfl⟩
  refine .inl ⟨_,_,step,?_⟩
  rw [range_error bad]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ArraySearch
