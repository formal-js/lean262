module

public import Ecma262.Runtime.ReflectAuditArguments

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

theorem Installed.after (installed : Installed r h)
    (same : ∀ id, h.objects id ≠ none → final.objects id = h.objects id) : Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [same i (by intro no; rw [no] at found; contradiction)]
    exact found
  refine ⟨prop installed.global,prop installed.tag,?_,?_⟩
  · obtain ⟨c,seen,rest⟩ := installed.ordinary
    exact ⟨c,(same _ (by simp [seen])).trans seen,rest⟩
  · intro op
    obtain ⟨fn,desc,entry⟩ := installed.methods op
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,prop desc,entry.after (same fn (by simp [atFn]))⟩

theorem Installed.fresh (installed : Installed r h) (space : h.objects o = none) (obj : Cell) :
    Installed r (h.set o obj) :=
  installed.after (fun i live => Heap.get_other h o i obj (by rintro rfl; exact live space))

def updated (k : Key) (value : Value) :=
  plain ((Ordinary.create none).put k ⟨.data value true,true,true⟩)

theorem Installed.define (installed : Installed r h)
    (found : h.objects o = some blank) (attrs : h.objects p = some blank) (k : Key) :
    Public (ecmaDispatch r) r h .defineProperty [.object o,keyValue k,.object p]
      (h.set o (lock k .undefined)) (.ok (.boolean true)) := by
  apply installed.ok (final := h.set o (lock k .undefined)) _ rfl
  intro fn
  change Runs _ _ (Reflect.defineProperty r (.object o) (keyValue k) (.object p)) _ _
  apply Runs.bind_normal (simple_key k r)
  apply Runs.bind_normal (empty_descriptor (h := enter h r fn) attrs r)
  exact .step (.invoke found (body := saveChange o blank (true,(lock k .undefined).base))
    rfl (.step (.write found) .done)) .done

theorem empty_write (found : h.objects o = some blank) (receiver : h.objects p = some blank)
    (k : Key) (v : Value) :
    Runs (ecmaDispatch initial opts host policy) h (invoke o (.set k v (.object p)))
      (h.set p (updated k v)) (.ok true) := by
  refine .step (response := .ok true) (h' := h.set p (updated k v))
    (.invoke found (body := ordinarySet o k v (.object p)) rfl ?_) .done
  refine .step (.invoke found (body := .done none) rfl .done)
    (.step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke receiver (body := .done none) rfl .done) ?_))
  exact .step (.invoke receiver (body := saveChange p blank (true,(updated k v).base))
    rfl (.step (.write receiver) .done)) .done

/-- On the same ordinary target, omitting the receiver creates an own
property. An explicit object gets the write instead. An explicitly
supplied undefined receiver yields false without a write or throw. -/
theorem Installed.set_receiver (installed : Installed r h)
    (found : h.objects o = some blank) (receiver : h.objects p = some blank) (k : Key) (v : Value) :
    Public (ecmaDispatch r) r h .set [.object o,keyValue k,v]
      (h.set o (updated k v)) (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r h .set [.object o,keyValue k,v,.object p]
      (h.set p (updated k v)) (.ok (.boolean true)) ∧
    Public (ecmaDispatch r) r h .set [.object o,keyValue k,v,.undefined] h (.ok (.boolean false)) := by
  refine ⟨installed.ok (final := h.set o (updated k v)) ?_ rfl,
    installed.ok (final := h.set p (updated k v)) ?_ rfl,installed.ok ?_ rfl⟩
  · intro fn
    change Runs _ _ (Reflect.set r (.object o) (keyValue k) v none) _ _
    apply Runs.bind_normal (simple_key k r)
    apply Runs.bind_normal (empty_write (h := enter h r fn) found found k v)
    exact .done
  · intro fn
    change Runs _ _ (Reflect.set r (.object o) (keyValue k) v (some (.object p))) _ _
    apply Runs.bind_normal (simple_key k r)
    apply Runs.bind_normal (empty_write (h := enter h r fn) found receiver k v)
    exact .done
  · intro fn
    change Runs _ _ (Reflect.set r (.object o) (keyValue k) v (some .undefined)) _ _
    apply Runs.bind_normal (simple_key k r)
    refine .step (response := .ok false) (h' := enter h r fn)
      (.invoke found (body := ordinarySet o k v .undefined) rfl ?_) .done
    exact .step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke found (body := .done none) rfl .done) .done)

end Ecma262.Runtime.ReflectAudit
