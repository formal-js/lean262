module

public import Ecma262.Runtime.BigIntAudit.Numerals
public import Ecma262.Runtime.ReflectAuditOrder

@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}


open ReferenceRecords OperatorsAudit
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark hooked mark_at pop_call)

namespace Order

def undef : Primitive := ⟨.undefined, by decide⟩

/-- Borrow Array.prototype.pop as @@toPrimitive. The hook receives the
number hint, writes a new length property, then returns undefined. -/
theorem pop_number (entry : Pop r h fn) (found : h.objects o = some (plain (hooked r fn))) :
    coercion (ecmaDispatch r) (toPrimitive r.options (.object o) .number)
      h (h.set o (mark (hooked r fn))) (.ok undef) := by
  rw [← run_coercion]
  have data : (plain (hooked r fn)).base.own (.sym r.options.toPrimitiveSymbol) =
      some ⟨.data (.object fn) true,true,true⟩ := by simp [plain,hooked,Ordinary.put]
  have method := StandardConstructors.Generic.readOwn
    (caller := r) (host := {}) (opts := {}) (policy := none) found rfl rfl data
  obtain ⟨f,live,_,_,yes,_⟩ := entry.live
  have action := pop_call entry found rfl rfl (by simp [hooked,lengthKey,Ordinary.put,Ordinary.create])
    [.string Hint.number.text]
  change Runs _ _ (Program.bind (read fn) fun c =>
    if c.callable then invoke fn (.call (.object o) [.string Hint.number.text])
    else .raise .typeError) _ _ at action
  rw [CollectionKeys.Methods.read_at live,yes,ite_eq_left rfl] at action
  apply Runs.bind_normal method
  refine .step (.read live) ?_
  simp only [Program.bind,yes]
  apply Runs.bind_normal action
  exact .done

theorem nan (entry : Pop r h fn) (found : h.objects o = some (plain (hooked r fn))) :
    coercion (ecmaDispatch r) (toNumber r.options (.object o))
      h (h.set o (mark (hooked r fn))) (.ok .nan) := by
  rw [toNumber,show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,coercion_bind]
  exact .inl ⟨_,_,pop_number entry found,rfl,rfl⟩

def raiseAt (r : Realm) (h : Heap) (err : ObjectId) (f : Fault) :=
  h.set err (errorCell (r.errorProto (.native f)))

theorem changed (found : h.objects o = some (plain (hooked r fn))) (space : h.objects err = none)
    (a b : Fault) :
    (raiseAt r h err a).objects o ≠ (raiseAt r (h.set o (mark (hooked r fn))) err b).objects o := by
  have ne : o ≠ err := by rintro rfl; rw [found] at space; contradiction
  unfold raiseAt
  rw [Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne,found]
  intro eq
  have missing : (plain (hooked r fn)).base.own lengthKey = none := by
    simp [plain,hooked,Ordinary.put,Ordinary.create,lengthKey]
  have changed : plain (hooked r fn) = mark (hooked r fn) :=
    Option.some.inj (eq.trans (Heap.get_set ..))
  rw [changed,mark_at] at missing
  contradiction

/-- Only an invalid receiver skips radix conversion. Undefined obtained
*by coercion* is NaN and does not trigger the absent-argument default. -/
theorem radix_order (installed : Installed r h) (entry : Pop r h fn)
    (found : h.objects o = some (plain (hooked r fn))) (space : h.objects err = none) (z : Int) :
    let before := raiseAt r h err .typeError
    let after := raiseAt r (h.set o (mark (hooked r fn))) err .rangeError
    Public (ecmaDispatch r) r h .toString (.object r.bigintProto) [.object o]
      before (.error (.thrown (.object err))) ∧
    Public (ecmaDispatch r) r h .toString (.bigint z) [.object o]
      after (.error (.thrown (.object err))) ∧
    before.objects o ≠ after.objects o := by
  intro before after
  refine ⟨installed.bare_prototype (.inl rfl) space,?_,changed found space _ _⟩
  have ne : o ≠ err := by rintro rfl; rw [found] at space; contradiction
  have fresh := (Heap.get_other h o err (mark (hooked r fn)) ne.symm).trans space
  refine installed.fault fresh (fun method => ?_) rfl
  apply Prototype.abrupt.mpr
  refine .inr ⟨z,.inl rfl,?_⟩
  rw [show argument [.object o] 0 = .object o from rfl,Prototype.radixEffect,ite_eq_right (by simp)]
  have inside : Pop r (enter h r method) fn := WeakConstructors.Entry.after entry rfl
  exact .inl ⟨_,_,nan inside found,rfl,rfl⟩

/-- A bad width stops before the second operand. Even when the width is
zero the second coercion is run and the new property survives its TypeError.
Using the same hook as the first operand yields width zero, then success. -/
theorem width_order (installed : Installed r h) (entry : Pop r h fn)
    (found : h.objects o = some (plain (hooked r fn))) (space : h.objects err = none)
    (signed : Bool) (recv : Value) (z : Int) :
    let op := Width.method signed
    let after := h.set o (mark (hooked r fn))
    let first := raiseAt r h err .rangeError
    let second := raiseAt r after err .typeError
    Public (ecmaDispatch r) r h op recv [.number (.inf false),.object o]
      first (.error (.thrown (.object err))) ∧
    Public (ecmaDispatch r) r h op recv [.number .zero,.object o]
      second (.error (.thrown (.object err))) ∧
    first.objects o ≠ second.objects o ∧
    Public (ecmaDispatch r) r h op recv [.object o,.bigint z] after (.ok (.bigint 0)) := by
  intro op after first second
  have ne : o ≠ err := by rintro rfl; rw [found] at space; contradiction
  have fresh := (Heap.get_other h o err (mark (hooked r fn)) ne.symm).trans space
  refine ⟨?_,?_,changed found space _ _,?_⟩
  · refine installed.fault space (fun method => ?_) rfl
    rw [effect_method]
    apply Width.abrupt.mpr
    left
    rw [show argument [.number (.inf false),.object o] 0 = .number (.inf false) from rfl,Width.numeric]
    exact ⟨rfl,rfl⟩
  · refine installed.fault fresh (fun method => ?_) rfl
    rw [effect_method]
    apply Width.abrupt.mpr
    refine .inr ⟨enter h r method,0,?_,?_⟩
    · rw [show argument [.number .zero,.object o] 0 = .number .zero from rfl,Width.numeric]
      exact ⟨rfl,rfl⟩
    have inside : Pop r (enter h r method) fn := WeakConstructors.Entry.after entry rfl
    exact .inl ⟨_,_,pop_number inside found,rfl,rfl⟩
  · refine installed.width (mid := after) (w := 0) (z := z) signed
      (fun method => ?_) (fun method => ?_) rfl ((Width.cut_iff _ _ _ _).mp rfl)
    · have inside : Pop r (enter h r method) fn := WeakConstructors.Entry.after entry rfl
      exact .inl ⟨_,_,nan inside found,rfl,rfl⟩
    rw [show argument [.object o,.bigint z] 1 = .bigint z from rfl,Width.big]
    exact ⟨rfl,rfl⟩

end Order
end Ecma262.Runtime.BigIntAudit
