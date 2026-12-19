module

public import Ecma262.Runtime.ReflectAuditDispatch
public import Ecma262.Runtime.ContainerIterators.Output

@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
variable {k : Key} {prot : Option ObjectId} {baseObj : Ordinary}

def plain (b : Ordinary) : Cell := {base := b}
def blank := plain (Ordinary.create none)
def lock (k : Key) (v : Value) :=
  plain ((Ordinary.create none).put k ⟨.data v false,false,false⟩)
def closed := plain (Ordinary.create none).preventExtensions

theorem own_locked (k : Key) (v : Value) :
    (lock k v).base.own k = some ⟨.data v false,false,false⟩ := by
  simp [lock,plain,Ordinary.put]

theorem absent (found : h.objects o = some blank) (k : Key) :
    Runs (ecmaDispatch initial opts host policy) h (hasProperty o k) h (.ok false) := by
  refine .step (.invoke found (body := ordinaryHas o k) rfl ?_) .done
  exact .step (.invoke found (body := .done none) rfl .done)
    (.step (.invoke found (body := .done none) rfl .done) .done)

theorem empty_descriptor (found : h.objects o = some blank) (r : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (toPropertyDescriptor r (.object o)) h (.ok {}) := by
  simp only [toPropertyDescriptor,optionalAccessor,optionalField,Bind.bind,Program.bind_assoc]
  have miss := absent (initial := initial) (opts := opts) (host := host) (policy := policy) found
  apply Runs.bind_normal (miss _)
  apply Runs.bind_normal (miss _)
  apply Runs.bind_normal (miss _)
  apply Runs.bind_normal (miss _)
  apply Runs.bind_normal (miss _)
  apply Runs.bind_normal (miss _)
  exact .done

theorem simple_key (k : Key) (r : Realm) :
    Runs δ h (propertyKey r (keyValue k)) h (.ok k) := by
  change ReferenceRecords.run _ _ _ _ _
  rw [key_step,ReferenceRecords.normalized]
  exact ⟨rfl,rfl⟩

theorem Installed.describe_missing (installed : Installed r h) (found : h.objects o = some blank)
    (k : Key) :
    Public (ecmaDispatch r) r h .getOwnPropertyDescriptor [.object o,keyValue k] h (.ok .undefined) := by
  apply installed.ok _ rfl
  intro fn
  change Runs _ _ (Reflect.getOwnPropertyDescriptor r (.object o) (keyValue k)) _ _
  apply Runs.bind_normal (simple_key k r)
  exact .step (.invoke found (body := .done none) rfl .done) .done

theorem Installed.get_data (installed : Installed r h) (found : h.objects o = some (lock k value)) :
    Public (ecmaDispatch r) r h .get [.object o,keyValue k] h (.ok value) := by
  apply installed.ok _ rfl
  intro fn
  change Runs _ _ (Reflect.get r (.object o) (keyValue k) none) _ _
  apply Runs.bind_normal (simple_key k r)
  exact StandardConstructors.Generic.readOwn (h := enter h r fn) found rfl rfl (own_locked k value)

theorem Installed.present (installed : Installed r h) (found : h.objects o = some (lock k value)) :
    Public (ecmaDispatch r) r h .has [.object o,keyValue k] h (.ok (.boolean true)) := by
  apply installed.ok _ rfl
  intro fn
  change Runs _ _ (Reflect.has r (.object o) (keyValue k)) _ _
  apply Runs.bind_normal (simple_key k r)
  refine .step (response := .ok true) (h' := enter h r fn) (.invoke found (body := ordinaryHas o k) rfl ?_) .done
  exact .step (.invoke found (body := .done (some ⟨.data value false,false,false⟩))
    (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,lock,plain,ordinaryBody,Ordinary.put]) .done) .done

theorem Installed.fixed_data (installed : Installed r h)
    (found : h.objects o = some (lock k value)) (newValue : Value) :
    Public (ecmaDispatch r) r h .deleteProperty [.object o,keyValue k] h (.ok (.boolean false)) ∧
    Public (ecmaDispatch r) r h .set [.object o,keyValue k,newValue] h (.ok (.boolean false)) := by
  constructor
  · apply installed.ok _ rfl
    intro fn
    change Runs _ _ (Reflect.deleteProperty r (.object o) (keyValue k)) _ _
    apply Runs.bind_normal (simple_key k r)
    refine .step (response := .ok false) (h' := enter h r fn) (.invoke found (body := saveChange o (lock k value)
      ((lock k value).base.delete k)) rfl ?_) ?_
    · rw [Ordinary.delete,own_locked]; exact .done
    · exact .done
  · apply installed.ok _ rfl
    intro fn
    change Runs _ _ (Reflect.set r (.object o) (keyValue k) newValue none) _ _
    apply Runs.bind_normal (simple_key k r)
    refine .step (response := .ok false) (h' := enter h r fn) (.invoke found (body := ordinarySet o k newValue (.object o)) rfl ?_) .done
    refine .step (.invoke found (body := .done ((lock k value).base.own k)) rfl .done) ?_
    rw [own_locked]
    exact .done

theorem Installed.define_closed (installed : Installed r h)
    (found : h.objects o = some closed) (attributes : h.objects p = some blank) (k : Key) :
    Public (ecmaDispatch r) r h .defineProperty [.object o,keyValue k,.object p] h
      (.ok (.boolean false)) := by
  apply installed.ok _ rfl
  intro fn
  change Runs _ _ (Reflect.defineProperty r (.object o) (keyValue k) (.object p)) _ _
  apply Runs.bind_normal (simple_key k r)
  apply Runs.bind_normal (empty_descriptor (h := enter h r fn) attributes r)
  exact .step (.invoke found (body := .done false) rfl .done) .done

theorem Installed.prevent (installed : Installed r h)
    (found : h.objects o = some (plain baseObj)) :
    Public (ecmaDispatch r) r h .preventExtensions [.object o] (h.set o (plain baseObj.preventExtensions))
      (.ok (.boolean true)) := by
  apply installed.ok (final := h.set o (plain baseObj.preventExtensions)) _ rfl
  intro fn
  exact .step (.invoke found (body := saveChange o (plain baseObj) (true,baseObj.preventExtensions))
    rfl (.step (.write found) .done)) .done

theorem Installed.extensibility (installed : Installed r h)
    (found : h.objects o = some (plain baseObj)) :
    Public (ecmaDispatch r) r h .isExtensible [.object o] h (.ok (.boolean baseObj.extensible)) ∧
    Public (ecmaDispatch r) r h .getPrototypeOf [.object o] h (.ok (protoValue baseObj.prototype)) :=
  ⟨installed.ok (fun _ => .step (.invoke found (body := .done baseObj.extensible) rfl .done) .done) rfl,
   installed.ok (fun _ => .step (.invoke found (body := .done baseObj.prototype) rfl .done) .done) rfl⟩

theorem Installed.prototype (installed : Installed r h)
    (found : h.objects o = some closed) (p : ObjectId) :
    Public (ecmaDispatch r) r h .setPrototypeOf [.object o,.null] h (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r h .setPrototypeOf [.object o,.object p] h (.ok (.boolean false)) :=
  ⟨installed.ok (fun _ => .step (.invoke found (body := .done true) rfl .done) .done) rfl,
   installed.ok (fun _ => .step (.invoke found (body := .done false) rfl .done) .done) rfl⟩

end Ecma262.Runtime.ReflectAudit
