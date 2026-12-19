module

public import Ecma262.Runtime.ReflectAuditFailure

@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

namespace Order

/-- A caller can borrow Array.prototype.pop as a conversion method or
accessor. Popping a missing length writes +0 to a new own property. -/
def Pop (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.array .pop) (lit "pop") 0 false

def mark (obj : Ordinary) :=
  plain (obj.put lengthKey ⟨.data (.number .zero) true,true,true⟩)

def hooked (r : Realm) (fn : ObjectId) :=
  (Ordinary.create none).put (.sym r.options.toPrimitiveSymbol)
    ⟨.data (.object fn) true,true,true⟩

def getter (fn : ObjectId) :=
  (Ordinary.create none).put (key "x") ⟨.accessor (some fn) none,false,true⟩

variable {obj : Ordinary}

theorem mark_at (obj : Ordinary) :
    (mark obj).base.own lengthKey = some ⟨.data (.number .zero) true,true,true⟩ := by
  simp [mark,plain,Ordinary.put]

theorem pop (found : h.objects o = some (plain obj))
    (ext : obj.extensible = true) (proto : obj.prototype = none)
    (missing : obj.own lengthKey = none) (r : Realm) :
    Runs (ecmaDispatch r) h (ArrayFn.pop r (.object o))
      (h.set o (mark obj)) (.ok .undefined) := by
  let d := ecmaDispatch r
  have own : Runs d h (invoke o (.own lengthKey)) h (.ok none) := by
    refine .step (.invoke found (body := .done (obj.own lengthKey)) rfl .done) ?_
    rw [missing]
    exact .done
  have parent : Runs d h (invoke o .getProto) h (.ok none) := by
    refine .step (.invoke found (body := .done obj.prototype) rfl .done) ?_
    rw [proto]
    exact .done
  have read : Runs d h (get o lengthKey) h (.ok .undefined) := by
    refine .step (response := .ok .undefined) (h' := h)
      (.invoke found (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
    apply Runs.bind_normal own
    apply Runs.bind_normal parent
    exact .done
  have len : Runs d h (lengthOfArrayLike r o) h (.ok 0) := by
    apply Runs.bind_normal read
    exact .done
  have create : Runs d h (createDataProperty o lengthKey (.number .zero))
      (h.set o (mark obj)) (.ok true) := by
    refine .step (response := .ok true) (h' := h.set o (mark obj)) (.invoke found
      (body := saveChange o (plain obj) (obj.defineOwnProperty lengthKey (dataDescriptor (.number .zero))))
      rfl ?_) .done
    rw [Ordinary.defineOwnProperty,missing,Descriptor.validate,ext]
    exact .step (.write found) .done
  have store : Runs d h (invoke o (.set lengthKey (.number .zero) (.object o)))
      (h.set o (mark obj)) (.ok true) := by
    refine .step (response := .ok true) (h' := h.set o (mark obj)) (.invoke found
      (body := ordinarySet o lengthKey (.number .zero) (.object o)) rfl ?_) .done
    apply Runs.bind_normal own
    apply Runs.bind_normal parent
    apply Runs.bind_normal own
    exact create
  have recv : Runs d h (ArrayFn.receiver r (.object o)) h (.ok (o,0)) :=
    Runs.bind_normal (k := fun n => .done (o,n)) len .done
  have zero : Runs d h (ArrayFn.setLength o 0) (h.set o (mark obj)) (.ok ()) := by
    apply Runs.bind_normal store
    exact .done
  apply Runs.bind_normal recv
  apply Runs.bind_normal zero
  exact .done

theorem pop_call (entry : Pop r h fn) (found : h.objects o = some (plain obj))
    (ext : obj.extensible = true) (proto : obj.prototype = none)
    (missing : obj.own lengthKey = none) (args : List Value) :
    Runs (ecmaDispatch r) h (call (.object fn) (.object o) args)
      (h.set o (mark obj)) (.ok .undefined) := by
  apply WeakConstructors.Entry.call_iff entry |>.mpr
  let inside := enter h r fn
  have result := pop (h := inside) found ext proto missing r
  exact withContext_restores _ h (inside.set o (mark obj)) _ _ _ (result.expose_normal r)

theorem pop_key (entry : Pop r h fn) (found : h.objects o = some (plain (hooked r fn))) :
    Runs (ecmaDispatch r) h (propertyKey r (.object o))
      (h.set o (mark (hooked r fn))) (.ok (key "undefined")) := by
  have data : (plain (hooked r fn)).base.own (.sym r.options.toPrimitiveSymbol) =
      some ⟨.data (.object fn) true,true,true⟩ := by simp [plain,hooked,Ordinary.put]
  have method := StandardConstructors.Generic.readOwn
    (caller := r) (host := {}) (opts := {}) (policy := none) found rfl rfl data
  obtain ⟨f,live,_,_,yes,_⟩ := entry.live
  have run := pop_call entry found rfl rfl (by simp [hooked,lengthKey,Ordinary.put,Ordinary.create])
    [.string Hint.string.text]
  change Runs _ _ (Program.bind (read fn) fun c =>
    if c.callable then invoke fn (.call (.object o) [.string Hint.string.text])
    else .raise .typeError) _ _ at run
  rw [CollectionKeys.Methods.read_at live,yes,ite_eq_left rfl] at run
  apply Runs.bind_normal method
  refine .step (.read live) ?_
  simp only [Program.bind,yes]
  apply Runs.bind_normal run
  exact .done


/-- A real side effect separates the three stages. A primitive target
fails before key conversion. With an object target the key is converted
even when the descriptor is null, and the new length survives the throw. -/
theorem define_order (installed : Installed r h) (entry : Pop r h fn)
    (found : h.objects o = some (plain (hooked r fn))) (free : h.objects err = none) :
    let after := h.set o (mark (hooked r fn))
    (plain (hooked r fn)).base.own lengthKey = none ∧
    after.objects o = some (mark (hooked r fn)) ∧
    (mark (hooked r fn)).base.own lengthKey = some ⟨.data (.number .zero) true,true,true⟩ ∧
    Public (ecmaDispatch r) r h .defineProperty [.null,.object o,.null]
      (typeError r h err) (.error (.thrown (.object err))) ∧
    Public (ecmaDispatch r) r h .defineProperty [.object o,.object o,.null]
      (typeError r after err) (.error (.thrown (.object err))) ∧
    (typeError r h err).objects o ≠ (typeError r after err).objects o := by
  intro after
  have missing : (plain (hooked r fn)).base.own lengthKey = none := by
    simp [plain,hooked,Ordinary.put,Ordinary.create,lengthKey]
  have ne : o ≠ err := by rintro rfl; rw [found] at free; contradiction
  have space : after.objects err = none := (Heap.get_other _ _ _ _ ne.symm).trans free
  refine ⟨missing,Heap.get_set ..,mark_at _,installed.nonobject free _ (by decide) _,?_,?_⟩
  · obtain ⟨method,lookup,link⟩ := installed.lookup (initial := r) (opts := {})
      (host := {}) (policy := none) .defineProperty
    let inside := enter h r method
    let last := enter after r method
    have atEntry : Pop r inside fn := WeakConstructors.Entry.after entry rfl
    have go : Runs (ecmaDispatch r) inside
        (Reflect.defineProperty r (.object o) (.object o) .null) last (.error (.fault .typeError)) := by
      apply Runs.bind_normal (pop_key atEntry found)
      exact .done
    refine ⟨method,lookup,link.call_iff.mpr ?_⟩
    exact withContext_restores _ h (typeError r last err) _ _ _
      (go.expose_fault r (o := err) space)
  · unfold typeError
    rw [Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne,found]
    intro eq
    have changed : plain (hooked r fn) = mark (hooked r fn) :=
      Option.some.inj (eq.trans (Heap.get_set ..))
    rw [changed,mark_at] at missing
    contradiction

/-- Omission of the receiver binds the pop getter to the target. An
explicit undefined instead fails inside pop, preserving the target.
The outer Reflect call propagates the already materialized exception. -/
theorem get_receiver (installed : Installed r h) (entry : Pop r h fn)
    (found : h.objects o = some (plain (getter fn))) (free : h.objects err = none) :
    Public (ecmaDispatch r) r h .get [.object o,.string (lit "x")]
      (h.set o (mark (getter fn))) (.ok .undefined) ∧
    Public (ecmaDispatch r) r h .get [.object o,.string (lit "x"),.undefined]
      (typeError r h err) (.error (.thrown (.object err))) := by
  have own : (getter fn).own (key "x") = some ⟨.accessor (some fn) none,false,true⟩ := by
    simp [getter,Ordinary.put]
  have read (method : ObjectId) (recv : Value) (endHeap : Heap) (out : Outcome Value)
      (run : Runs (ecmaDispatch r) (enter h r method) (call (.object fn) recv []) endHeap out) :
      Runs (ecmaDispatch r) (enter h r method) (invoke o (.get (key "x") recv)) endHeap out := by
    refine .step (response := out) (h' := endHeap)
      (.invoke found (body := ordinaryGet o (key "x") recv) rfl ?_) .done
    refine .step (.invoke found (body := .done ((getter fn).own (key "x"))) rfl .done) ?_
    rw [own]
    exact run
  constructor
  · apply installed.ok (final := h.set o (mark (getter fn))) _ rfl
    intro method
    have atEntry : Pop r (enter h r method) fn := WeakConstructors.Entry.after entry rfl
    exact read method (.object o) _ _ (pop_call atEntry found rfl rfl
      (by simp [getter,Ordinary.put,Ordinary.create,show lengthKey ≠ key "x" by decide]) [])
  · obtain ⟨method,lookup,link⟩ := installed.lookup (initial := r) (opts := {})
      (host := {}) (policy := none) .get
    let inside := enter h r method
    let last := typeError r inside err
    have atEntry : Pop r inside fn := WeakConstructors.Entry.after entry rfl
    have inner : Runs (ecmaDispatch r) inside (call (.object fn) .undefined []) last
        (.error (.thrown (.object err))) := by
      apply WeakConstructors.Entry.call_iff atEntry |>.mpr
      exact withContext_restores _ inside (typeError r (enter inside r fn) err) _ _ _
        (Runs.expose_fault r (kind := .typeError) .done free)
    have go := read method _ _ _ inner
    exact ⟨method,lookup,link.call_iff.mpr
      (withContext_restores _ h last _ _ _ (go.expose_thrown r))⟩

end Order

end Ecma262.Runtime.ReflectAudit
