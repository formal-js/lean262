module

public import Ecma262.Runtime.ReflectAuditOrder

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

namespace Order
variable {marker getterId index : ObjectId}

def bound (r : Realm) (fn marker : ObjectId) : Cell :=
  {base := Ordinary.create (some r.functionProto),flavor := .bound fn .undefined [.object marker],
    callable := true,constructor := false}

def list (getterId : ObjectId) :=
  plain (((Ordinary.create none).put lengthKey (ArrayInstances.lengthProp 1 true)).put
    (key "0") ⟨.accessor (some getterId) none,false,true⟩)

theorem bind_prevent (link : Link r h .preventExtensions fn)
    (free : h.objects getterId = none) (marker : ObjectId) :
    Runs (ecmaDispatch r) h (boundFunctionCreate fn .undefined [.object marker])
      (h.set getterId (bound r fn marker)) (.ok getterId) := by
  obtain ⟨c,found,_,code,_,ctor,proto,_⟩ := link.2.live
  refine .step (.invoke found (body := .done (some r.functionProto)) ?_ .done)
    (.step (.read found) ?_)
  · simp [ecmaDispatch,runtimeDispatch,builtinBody,code,ordinaryBody,proto]
  simp only [Program.bind,ctor]
  exact .step (.alloc free) .done

/-- A zero-index getter invokes a bound Reflect.preventExtensions.
Its marker gives a visible effect during CreateListFromArrayLike. -/
theorem list_effect (link : Link r h .preventExtensions fn)
    (callback : h.objects getterId = some (bound r fn marker))
    (openMarker : h.objects marker = some blank) (items : h.objects index = some (list getterId)) :
    Runs (ecmaDispatch r) h (createListFromArrayLike r (.object index) Program.done)
      (h.set marker closed) (.ok [.boolean true]) := by
  let d := ecmaDispatch r
  have one : Runs d h (lengthOfArrayLike r index) h (.ok 1) := by
    have seen : (list getterId).base.own lengthKey = some (ArrayInstances.lengthProp 1 true) := by
      simp [list,plain,Ordinary.put,show lengthKey ≠ key "0" by decide]
    have go := StandardConstructors.Generic.asReceiver (caller := r) (opts := {})
      (host := {}) (policy := none) (n := 1) (w := true) items rfl rfl seen (by decide) r
    change Runs d h (Program.bind (lengthOfArrayLike r index) fun n => .done (index,n)) h (.ok (index,1)) at go
    rcases Conventions.question_iff.mp go with ⟨_,_,normal,done⟩|⟨_,_,bad⟩
    · cases done; exact normal
    · contradiction
  have prevent : Runs d h (call (.object fn) .undefined [.object marker])
      (h.set marker closed) (.ok (.boolean true)) := by
    apply link.call_iff.mpr
    have inner : Runs d (enter h r fn) (reflectMethod r .preventExtensions [.object marker])
        ((enter h r fn).set marker closed) (.ok (.boolean true)) :=
      .step (.invoke openMarker (body := saveChange marker blank
        (true,(Ordinary.create none).preventExtensions)) rfl (.step (.write openMarker) .done)) .done
    exact withContext_restores _ h ((enter h r fn).set marker closed) _ _ _ (inner.expose_normal r)
  have getItem : Runs d h (get index (key "0"))
      (h.set marker closed) (.ok (.boolean true)) := by
    refine .step (response := .ok (.boolean true)) (h' := h.set marker closed)
      (.invoke items (body := ordinaryGet index (key "0") (.object index)) rfl ?_) .done
    refine .step (.invoke items (body := .done (some ⟨.accessor (some getterId) none,false,true⟩))
      ?_ .done) ?_
    · simp [d,ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,list,plain,Ordinary.put]
    exact .step (.read callback) (.step (.invoke callback
      (body := call (.object fn) .undefined [.object marker]) rfl prevent) .done)
  apply Runs.bind_normal one
  simp only [show List.range 1 = [0] from rfl,List.mapM,List.mapM.loop,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (StandardConstructors.Generic.zeroKey _ _)
  apply Runs.bind_normal getItem
  exact .done

def invokeArgs (construct : Bool) (target args : ObjectId) : List Value :=
  if construct then [.object target,.object args] else [.object target,.undefined,.object args]

def invokeMethod (construct : Bool) : ReflectMethod :=
  if construct then .construct else .apply

/-- Both valid guards allow conversion even though invoking the revoked
target subsequently throws. A proxy's callability survives revocation. -/
theorem after_list (link : Link r h .preventExtensions fn)
    (callback : h.objects getterId = some (bound r fn marker))
    (openMarker : h.objects marker = some blank) (items : h.objects index = some (list getterId))
    (target : h.objects o = some revoked) (ctor : Bool) :
    Runs (ecmaDispatch r) h (reflectMethod r (invokeMethod ctor) (invokeArgs ctor o index))
      (stopped (h.set marker closed) (invokeMethod ctor)) (.error (.fault .typeError)) := by
  have ne : o ≠ marker := by
    rintro rfl; rw [target] at openMarker
    have no := congrArg Cell.callable (Option.some.inj openMarker)
    contradiction
  have same := (Heap.get_other h marker o closed ne).trans target
  have convert := list_effect link callback openMarker items
  cases ctor <;> refine .step (.read target) ?_ <;>
    change Runs _ _ (Program.bind (createListFromArrayLike r (.object index) Program.done) _) _ _ <;>
    apply Runs.bind_normal convert
  · exact .step .contexts (.step .replaceContexts (.step (.read same)
      (.step (.invoke same (body := .raise .typeError) rfl .done) .done)))
  · exact .step (.invoke same (body := .raise .typeError) rfl .done) .done

theorem argument_order (installed : Installed r h) (link : Link r h .preventExtensions fn)
    (callback : h.objects getterId = some (bound r fn marker))
    (openMarker : h.objects marker = some blank) (items : h.objects index = some (list getterId))
    (target : h.objects o = some revoked) (free : h.objects err = none) :
    let after := h.set marker closed
    Public (ecmaDispatch r) r h .construct [.object o,.object index,.undefined]
      (typeError r h err) (.error (.thrown (.object err))) ∧
    (typeError r h err).objects marker = some blank ∧
    (typeError r after err).objects marker = some closed ∧
    ∀ ctor, Public (ecmaDispatch r) r h (invokeMethod ctor) (invokeArgs ctor o index)
      (typeError r after err) (.error (.thrown (.object err))) := by
  intro after
  have ne : marker ≠ err := by
    rintro rfl; rw [openMarker] at free; contradiction
  have space : after.objects err = none := (Heap.get_other _ _ _ _ ne.symm).trans free
  refine ⟨installed.explicit_undefined target rfl free _,
    (Heap.get_other _ _ _ _ ne).trans openMarker,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),?_⟩
  intro ctor
  obtain ⟨id,lookup,method⟩ := installed.lookup (initial := r) (opts := {}) (host := {})
    (policy := none) (invokeMethod ctor)
  let inside := enter h r id
  let last := stopped (inside.set marker closed) (invokeMethod ctor)
  have linked : Link r inside .preventExtensions fn := ⟨link.1,link.2.after rfl⟩
  have go := after_list linked callback openMarker items target ctor
  have fresh : last.objects err = none := by cases ctor <;> exact space
  refine ⟨id,lookup,method.observed_iff.mpr
    ⟨last,typeError r last err,.fault .typeError,?_,⟨err,fresh,rfl,rfl⟩,?_⟩⟩
  · rw [← exact_steps]; exact go
  · cases ctor <;> rfl

end Order
end Ecma262.Runtime.ReflectAudit
