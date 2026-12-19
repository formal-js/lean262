import Ecma262.Runtime.TypedIndex
import Checks.Constructors

namespace Checks.TypedIndex
open Ecma262 Runtime Runtime.TypedIndex RealmLayout RealmStages
open WeakConstructors (enter)
open TypedConstructors (Abstract Zeroed zero)
open TypedPublic (publicCall Link)
open ReferenceRecords (run)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h : Heap} {args : List Value}
  {o buf g fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {e : Buffer.Element} {n : Nat} {op : Operation}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem initialized (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Abstract r b.heap ∧ ∀ op args err, b.heap.objects err = none →
        Runs (ecmaDispatch r opts host policy) b.heap
          (publicCall r (label op) (.object r.typedArrayProto) args)
          (b.heap.set err (errorCell (r.errorProto (.native .typeError))))
          (.error (.thrown (.object err))) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have installed : Abstract r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  exact ⟨_,_,boot,installed,fun _ _ _ free => prototype_rejected installed free⟩

theorem link (ins : Abstract r h) (op : Operation) :
    ∃ fn, Link r h (label op) (arity op) (.typedMethod (code op)) fn :=
  ins.methods _ (listed op)

def snapshot (o buf : ObjectId) (e : Buffer.Element) (n : Nat) : TypedWitness :=
  ⟨o,fixedTypedArray buf e 0 n,some (e.size * n)⟩

theorem entered (fresh : Zeroed h r e o buf n) (fn : ObjectId) :
    Zeroed (enter h r fn) r e o buf n :=
  ⟨fresh.distinct,fresh.view,fresh.backing,fresh.bounded⟩

theorem snap (fresh : Zeroed h r e o buf n) (fn : ObjectId) :
    validate dispatch (.object o) (enter h r fn) (enter h r fn) (.ok (snapshot o buf e n)) :=
  (zeroed_validate (entered fresh fn)).mpr ⟨rfl,rfl⟩

theorem empty (ins : Abstract r h) (fresh : Zeroed h r e o buf 0)
    (search : op ∈ [.includes,.indexOf,.lastIndexOf]) :
    Runs dispatch h (publicCall r (label op) (.object o) args) h
      (.ok (if op = .includes then .boolean false else ArrayFn.missingIndex)) := by
  obtain ⟨fn,l⟩ := link ins op
  apply (observed_ok ins l).mpr
  exact ⟨_,_,enter h r fn,snap fresh fn,by rw [empty_search search rfl]; exact ⟨rfl,rfl⟩,rfl⟩

theorem iterators (ins : Abstract r h) (fresh : Zeroed h r e o buf n)
    (newId : h.objects g = none) (kind : Collections.IterKind) :
    Runs dispatch h (publicCall r (ArrayIteration.name kind) (.object o) args)
      (h.set g (iterCell r o kind)) (.ok (.object g)) := by
  obtain ⟨fn,l⟩ := link ins (.iter kind)
  apply (created ins l).mpr
  exact ⟨_,_,_,snap fresh fn,newId,rfl,rfl⟩

theorem symbol (ins : Abstract r h) (fresh : Zeroed h r e o buf n)
    (newId : h.objects g = none) :
    Runs dispatch h (symbolCall r (.object o) args)
      (h.set g (iterCell r o .value)) (.ok (.object g)) :=
  (alias_iff ins).mpr (iterators ins fresh newId .value)

def needle (e : Buffer.Element) := if e.big then Value.bigint 0 else Value.number .negZero

theorem hit_zero (fresh : Zeroed h r e o buf n) {i : Nat} (inside : i < n)
    (mode : ArraySearch.Mode) :
    probe dispatch o mode (needle e) i h h (.ok true) := by
  have pos : 0 < e.size := by cases e with | float f => cases f <;> decide | _ => decide
  have safe := Nat.lt_trans inside (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos) fresh.bounded)
  have idx := (Index.typed_index_iff _ _).mpr (Index.at_ofInt i safe)
  have read : getElement dispatch o (Number.ofInt i) h h (.ok (typedValue (zero e))) := by
    rw [← run_get,run]
    simpa only [ite_eq_left inside] using fresh.value (δ := dispatch) idx
  have cmp : Runtime.ArraySearch.compare mode (needle e) (typedValue (zero e)) = true := by
    unfold needle zero
    split <;> cases mode <;> decide
  cases mode with
  | includes => exact .inl ⟨_,_,read,rfl,congrArg _ cmp.symm⟩
  | strict =>
    apply (strict_probe (view := fixedTypedArray buf e 0 n) fresh.view rfl rfl safe).mpr
    have yes : valid dispatch o (Number.ofInt i) h h (.ok true) := by
      rw [← run_valid,run]
      simpa only [decide_eq_true inside] using fresh.valid (δ := dispatch) idx
    exact .inl ⟨_,true,yes,.inl ⟨_,_,read,rfl,congrArg _ cmp.symm⟩⟩

theorem search_hits (ins : Abstract r h) (fresh : Zeroed h r e o buf 2) :
    Runs dispatch h (publicCall r (lit "includes") (.object o) [needle e]) h (.ok (.boolean true)) ∧
    Runs dispatch h (publicCall r (lit "indexOf") (.object o) [needle e]) h (.ok (ArrayFn.number 0)) ∧
    Runs dispatch h (publicCall r (lit "lastIndexOf") (.object o) [needle e]) h (.ok (ArrayFn.number 1)) ∧
    Runs dispatch h (publicCall r (lit "lastIndexOf") (.object o) [needle e,.undefined])
      h (.ok (ArrayFn.number 0)) := by
  obtain ⟨f,a⟩ := link ins .includes
  obtain ⟨g,b⟩ := link ins .indexOf
  obtain ⟨j,c⟩ := link ins .lastIndexOf
  have first (fn : ObjectId) : ArraySearch.normalize dispatch r .undefined 2
      (enter h r fn) (enter h r fn) (.ok (.finite 0)) :=
    .inl ⟨_,.nan,⟨rfl,rfl⟩,rfl,rfl⟩
  refine ⟨(observed_ok ins a).mpr ⟨_,_,enter h r f,snap fresh f,?_,rfl⟩,
    (observed_ok ins b).mpr ⟨_,_,enter h r g,snap fresh g,?_,rfl⟩,
    (observed_ok ins c).mpr ⟨_,_,enter h r j,snap fresh j,?_,rfl⟩,
    (observed_ok ins c).mpr ⟨_,_,enter h r j,snap fresh j,?_,rfl⟩⟩
  · exact .inl ⟨_,_,first f,.inl ⟨_,true,hit_zero (entered fresh f) (i := 0) (by decide) .includes,rfl,rfl⟩⟩
  · exact .inl ⟨_,_,first g,.inl ⟨_,true,hit_zero (entered fresh g) (i := 0) (by decide) .strict,rfl,rfl⟩⟩
  · exact .inl ⟨_,true,hit_zero (entered fresh j) (i := 1) (by decide) .strict,rfl,rfl⟩
  · exact .inl ⟨_,_,first j,.inl ⟨_,true,hit_zero (entered fresh j) (i := 0) (by decide) .strict,rfl,rfl⟩⟩

theorem at_infinite (ins : Abstract r h) (fresh : Zeroed h r e o buf n) (negative : Bool) :
    Runs dispatch h (publicCall r (lit "at") (.object o) [.number (.inf negative)]) h
      (.ok .undefined) := by
  obtain ⟨f,a⟩ := link ins .getAt
  apply (observed_ok ins a).mpr
  exact ⟨_,_,enter h r f,snap fresh f,
    .inl ⟨_,.inf negative,.inl ⟨_,.inf negative,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem infinite_invalid (fresh : Zeroed h r e o buf n) (negative : Bool) :
    valid dispatch o (.inf negative) h h (.ok false) := by
  apply (fixed_valid (view := fixedTypedArray buf e 0 n)
    (b := BufferConstructors.localSlots (e.size * n) none)
    fresh.view rfl fresh.backing rfl rfl).mpr
  exact ⟨rfl,by simp [show typedIndex (.inf negative) = none from rfl]⟩

/-- An invalid index does not mask a failed BigInt conversion. For the
other element types the same undefined value converts to NaN before
the range check. Both paths materialize the exact exception object. -/
theorem with_infinite (ins : Abstract r h) (fresh : Zeroed h r e o buf n)
    (free : h.objects err = none) (negative : Bool) :
    let kind : Fault := if e.big then .typeError else .rangeError
    Runs dispatch h
      (publicCall r (lit "with") (.object o) [.number (.inf negative),.undefined])
      (h.set err (errorCell (r.errorProto (.native kind))))
      (.error (.thrown (.object err))) := by
  intro kind
  obtain ⟨f,a⟩ := link ins .replaceAt
  let m := enter h r f
  apply (public_iff ins a).mpr
  refine ⟨m,m.set err (errorCell (r.errorProto (.native kind))),.fault kind,?_,
    ⟨err,free,rfl,rfl⟩,rfl⟩
  refine .inl ⟨_,_,snap fresh f,.inl ⟨m,.inf negative,
    .inl ⟨_,.inf negative,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩⟩
  change replace dispatch r (snapshot o buf e n) .undefined (.inf negative) m m (.error (.fault kind))
  unfold kind
  split
  next big =>
    rw [conversion_first (by exact big)]
    exact ⟨rfl,rfl⟩
  next small =>
    have num : (snapshot o buf e n).view.element.big = false := Bool.eq_false_iff.mpr small
    rw [replace,missing_number num,ReferenceRecords.followed_success]
    exact .inl ⟨_,false,infinite_invalid (entered fresh f) negative,rfl,rfl⟩

theorem iterators_reject_detached (ins : Abstract r h) {c backing : Cell} {view : TypedArraySlots}
    {b : BufferSlots} (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (fixed : b.growable = false) (off : b.detached = true)
    (newId : h.objects err = none) :
    Runs dispatch h (symbolCall r (.object o) args)
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  apply (alias_iff ins).mpr
  exact invalid_receiver (op := .iter .value) ins found typed seen slot fixed
    (by rw [ite_eq_left off]; rfl) newId

end Checks.TypedIndex
