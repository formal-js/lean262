module

public import Ecma262.Runtime.IteratorConstructors.Constructor

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open StandardObjects
open WeakConstructors (enter wrap Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o p g s err : ObjectId} {a : Access}
  {recv : Value} {v : Value} {c : Cell} {δ : Dispatch} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Pair.read (pair : Pair r h a g s) (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object g) recv args) h (.ok (a.value r)) := by
  apply pair.getter.call_iff.mpr
  apply PromiseAudit.States.active_normal.mpr
  refine ⟨enter h r g,?_,rfl⟩
  cases a <;> exact .done

theorem Pair.get (pair : Pair r h a g s) (live : Installed r h) (recv : Value) :
    Runs dispatch h (invoke r.iteratorProto (.get (a.prop r) recv)) h (.ok (a.value r)) := by
  obtain ⟨c,found,flavor,plain,_⟩ := live.sync.live
  have desc := pair.descriptor
  simp only [own,found,Option.bind_some] at desc
  refine .step (.invoke found (body := ordinaryGet r.iteratorProto (a.prop r) recv) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody]
  refine .step (.invoke found (body := .done (some ⟨.accessor (some g) (some s),false,true⟩))
    ?_ .done) (pair.read recv [])
  simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody,desc]

theorem Installed.accessor (live : Installed r h) (a : Access) :
    Runs dispatch h (get r.iteratorProto (a.prop r)) h (.ok (a.value r)) := by
  obtain ⟨_,_,pair⟩ := live.access a
  exact pair.get live _

theorem Pair.write_iff (pair : Pair r h a g s) (args : List Value) :
    Runs dispatch h (call (.object s) recv args) final out ↔
    Runs dispatch h (wrap r s (do
      setterThatIgnoresPrototypeProperties recv r.iteratorProto (a.prop r) (argument args 0)
      return .undefined)) final out := by
  rw [pair.setter.call_iff]
  cases a <;> rfl

theorem Pair.reject (pair : Pair r h a g s) (args : List Value)
    (invalid : (∀ o, recv ≠ .object o) ∨ recv = .object r.iteratorProto)
    (fresh : h.objects err = none) :
    Runs dispatch h (call (.object s) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply (pair.write_iff args).mpr
  have fault : setterThatIgnoresPrototypeProperties recv r.iteratorProto (a.prop r) (argument args 0) =
      .raise .typeError := by
    rcases invalid with nonobject|rfl
    · cases recv <;> first | rfl | exact False.elim (nonobject _ rfl)
    · simp [setterThatIgnoresPrototypeProperties,requireObject,bind,Program.bind,Program.done]
  rw [fault]
  exact withContext_restores _ h ((enter h r s).set err
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

/-- For every object except the home object, the operation branches on
[[GetOwnProperty]], including errors and the heap effects of a proxy. -/
theorem setter_iff (ne : o ≠ p) :
    Runs δ h (setterThatIgnoresPrototypeProperties (.object o) p k v) final out ↔
      (∃ mid desc, Runs δ h (invoke o (.own k)) mid (.ok desc) ∧
        Runs δ mid (if desc.isSome then set o k v true else createDataPropertyOrThrow o k v)
          final out) ∨
      (∃ err, Runs δ h (invoke o (.own k)) final (.error err) ∧ out = .error err) := by
  simp only [setterThatIgnoresPrototypeProperties,requireObject,Bind.bind,Program.done,
    Program.bind,ne,↓reduceIte]
  rw [show hasOwnProperty o k = Program.bind (invoke o (.own k)) (fun d => .done d.isSome)
    from rfl,Program.bind_assoc,Conventions.question_iff]
  rfl

def shadow (c : Cell) (k : Key) (v : Value) :=
  {c with base := c.base.put k ⟨.data v true,true,true⟩}

theorem shadow_own (c : Cell) (k : Key) (v : Value) :
    (shadow c k v).base.own k = some ⟨.data v true,true,true⟩ := by simp [shadow,Ordinary.put]

theorem create_own (found : h.objects o = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (ext : c.base.extensible = true)
    (missing : c.base.own k = none) (ne : o ≠ p) (v : Value) :
    Runs dispatch h (setterThatIgnoresPrototypeProperties (.object o) p k v)
      (h.set o (shadow c k v)) (.ok ()) := by
  apply (setter_iff ne).mpr
  refine Or.inl ⟨h,none,?_,?_⟩
  · refine .step (.invoke found (body := .done none) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,missing]
  · have change : c.base.defineOwnProperty k (dataDescriptor v) = (true,(shadow c k v).base) := by
      rw [Ordinary.defineOwnProperty,missing,ext];rfl
    refine .step (.invoke found (body := saveChange o c (true,(shadow c k v).base))
      ?_ (.step (.write found) .done)) .done
    simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,change]

theorem Pair.create (pair : Pair r h a g s) (found : h.objects o = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none) (ext : c.base.extensible = true)
    (missing : c.base.own (a.prop r) = none) (ne : o ≠ r.iteratorProto) (v : Value) :
    Runs dispatch h (call (.object s) (.object o) [v])
      (h.set o (shadow c (a.prop r) v)) (.ok .undefined) := by
  apply (pair.write_iff [v]).mpr
  apply PromiseAudit.States.active_normal.mpr
  refine ⟨(enter h r s).set o (shadow c (a.prop r) v),?_,rfl⟩
  exact Runs.bind_normal (create_own (h := enter h r s) found kind plain ext missing ne v) .done

theorem Pair.assign (pair : Pair r h a g s) (live : Installed r h)
    (done : Runs dispatch h (call (.object s) recv [v]) final (.ok .undefined)) :
    Runs dispatch h (invoke r.iteratorProto (.set (a.prop r) v recv)) final (.ok true) := by
  obtain ⟨c,found,kind,plain,_⟩ := live.sync.live
  have desc := pair.descriptor
  simp only [own,found,Option.bind_some] at desc
  refine .step (.invoke found (body := ordinarySet r.iteratorProto (a.prop r) v recv) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  refine .step (.invoke found (body := .done (some ⟨.accessor (some g) (some s),false,true⟩))
    ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,desc]
  exact Runs.bind_normal (k := fun _ => Program.done true) done .done

/-- Assigning either web-compatible accessor through the prototype
chain creates an enumerable writable own property on a fresh receiver. -/
theorem Installed.shadowing (live : Installed r h) (a : Access)
    (found : h.objects o = some c) (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (parent : c.base.prototype = some r.iteratorProto) (ext : c.base.extensible = true)
    (missing : c.base.own (a.prop r) = none) (v : Value) (strict : Bool) :
    Runs dispatch h (set o (a.prop r) v strict)
      (h.set o (shadow c (a.prop r) v)) (.ok ()) := by
  obtain ⟨g,s,pair⟩ := live.access a
  have ne : o ≠ r.iteratorProto := by
    intro eq; subst o
    have desc := pair.descriptor
    simp [own,found,missing] at desc
  have done := pair.assign (initial := initial) (opts := opts) (host := host) (policy := policy)
    live (pair.create found kind plain ext missing ne v)
  refine .step (response := .ok true)
    (.invoke found (body := ordinarySet o (a.prop r) v (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  · refine .step (.invoke found (body := .done none) ?_ .done) ?_
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,missing]
    · refine .step (.invoke found (body := .done (some r.iteratorProto)) ?_ .done) done
      simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,parent]

end Ecma262.Runtime.IteratorConstructors
