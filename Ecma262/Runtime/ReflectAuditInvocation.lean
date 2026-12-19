module

public import Ecma262.Runtime.ReflectAuditOrdinary
public import Ecma262.Runtime.StandardConstructors.ArrayExecution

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
open ContainerIterators (pairCell pairHeap)

theorem Installed.keys (installed : Installed r h)
    (found : h.objects o = some (plain obj)) (keys : obj.ownPropertyKeys = [k,l])
    (fresh : h.objects p = none) :
    Public (ecmaDispatch r) r h .ownKeys [.object o]
      (pairHeap r h p (keyValue k) (keyValue l)) (.ok (.object p)) ∧
      StandardConstructors.Array.Contents r.arrayProto 2 [keyValue k,keyValue l]
        (pairCell r (keyValue k) (keyValue l)) := by
  have result := ContainerIterators.pair (TemplateAudit.ecma r {} {} none) fresh r (keyValue k) (keyValue l)
  refine ⟨installed.ok (final := pairHeap r h p (keyValue k) (keyValue l)) ?_ rfl,result.2⟩
  intro fn
  have inner := (ContainerIterators.pair (h := enter h r fn) (TemplateAudit.ecma r {} {} none)
    fresh r (keyValue k) (keyValue l)).1
  refine .step (.invoke found (body := .done obj.ownPropertyKeys) rfl .done) ?_
  rw [keys]
  exact inner.bind_normal .done

/-- A one-element list with an ordinary length property, exercising
LengthOfArrayLike, index stringification and the indexed read. -/
theorem singleton (found : h.objects o = some (StandardConstructors.Generic.inserted v)) (r : Realm) :
    Runs (ecmaDispatch initial opts host policy) h (createListFromArrayLike r (.object o) Program.done)
      h (.ok [v]) := by
  let d := ecmaDispatch initial opts host policy
  have first : Runs d h (get o (key "0")) h (.ok v) :=
    StandardConstructors.Generic.readOwn found rfl rfl (StandardConstructors.Generic.inserted_props v).2
  have one : Runs d h (lengthOfArrayLike r o) h (.ok 1) := by
    have go := StandardConstructors.Generic.asReceiver (caller := initial) (opts := opts)
      (host := host) (policy := policy) (n := 1) (w := true) found rfl rfl
      (StandardConstructors.Generic.inserted_props v).1 (by decide) r
    change Runs d h (Program.bind (lengthOfArrayLike r o) fun n => .done (o,n)) h (.ok (o,1)) at go
    rcases Conventions.question_iff.mp go with ⟨_,_,normal,done⟩|⟨_,_,bad⟩
    · cases done; exact normal
    · contradiction
  apply Runs.bind_normal one
  simp only [show List.range 1 = [0] from rfl,List.mapM,List.mapM.loop,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (StandardConstructors.Generic.zeroKey _ _)
  apply Runs.bind_normal first
  exact .done

theorem Installed.apply_one (installed : Installed r h)
    (target : Link r h .getPrototypeOf p)
    (list : h.objects o = some (StandardConstructors.Generic.inserted (.object r.reflectObject)))
    (recv : Value) :
    Public (ecmaDispatch r) r h .apply [.object p,recv,.object o] h (.ok (.object r.objectProto)) := by
  obtain ⟨c,live,_,_,yes,_⟩ := target.2.live
  obtain ⟨cell,seen,flavor,plain,proto,_⟩ := installed.ordinary
  obtain ⟨fn,lookup,link⟩ := installed.lookup (initial := r) (opts := {}) (host := {}) (policy := none) .apply
  let inside := enter h r fn
  have inner : Runs (ecmaDispatch r) inside (call (.object p) recv [.object r.reflectObject])
      inside (.ok (.object r.objectProto)) := by
    have retained : Link r inside .getPrototypeOf p := ⟨target.1,target.2.after rfl⟩
    apply retained.call_iff.mpr
    have go : Runs (ecmaDispatch r) (enter inside r p)
        (reflectMethod r .getPrototypeOf [.object r.reflectObject]) (enter inside r p)
        (.ok (.object r.objectProto)) := by
      refine .step (.invoke seen (body := .done (some r.objectProto)) ?_ .done) .done
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,proto]
    exact withContext_restores _ inside (enter inside r p) _ _ _ (go.expose_normal r)
  refine ⟨fn,lookup,link.observed_iff.mpr ⟨inside,?_,rfl⟩⟩
  change ReferenceRecords.followed (ReferenceRecords.objectSlot p) _ _ _ _
  refine .inl ⟨enter h r fn,c,⟨c,live,rfl,rfl⟩,?_⟩
  simp only [yes,ite_true]
  refine .inl ⟨_,_,singleton (h := enter h r fn) list r,.inl ⟨inside,(),⟨rfl,rfl⟩,?_⟩⟩
  rw [← ReferenceRecords.run_call]
  exact inner

/-- Omission of newTarget uses the requested constructor. Contrast with
the explicit-undefined case, rejected before list conversion. -/
theorem Installed.construct_one (installed : Installed r h)
    (arrays : StandardConstructors.Installed r h .array)
    (list : h.objects o = some (StandardConstructors.Generic.inserted (.boolean true)))
    (free : h.objects p = none) :
    ∃ after obj, Public (ecmaDispatch r) r h .construct [.object r.arrayConstructor,.object o]
        after (.ok (.object p)) ∧ after.objects p = some obj ∧
      StandardConstructors.Array.Contents r.arrayProto 1 [.boolean true] obj := by
  obtain ⟨fn,lookup,link⟩ := installed.lookup (initial := r) (opts := {}) (host := {}) (policy := none) .construct
  let inside := enter h r fn
  have own : StandardConstructors.Installed r inside .array := ⟨arrays.function,arrays.back⟩
  obtain ⟨last,obj,built,_,seen,contents⟩ := own.array_direct (caller := r)
    (opts := {}) (host := {}) (policy := none) free (args := [.boolean true])
    (n := 1) (vs := [.boolean true]) rfl .undefined
  refine ⟨{last with contexts := h.contexts},obj,⟨fn,lookup,link.observed_iff.mpr
    ⟨last,?_,rfl⟩⟩,seen,contents⟩
  rw [← exact_steps]
  change Runs _ _ (Reflect.construct r (.object r.arrayConstructor) (.object o) none) _ _
  apply Runs.bind_normal own.constructor
  apply Runs.bind_normal (singleton (h := inside) list r)
  exact built.bind_normal .done

end Ecma262.Runtime.ReflectAudit
