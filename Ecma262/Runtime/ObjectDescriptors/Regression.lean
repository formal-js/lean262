module

public import Ecma262.Runtime.ObjectDescriptors.Define
public import Ecma262.Runtime.ReflectAuditOrdinary

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

open ReflectAudit (plain lock)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace TwoPhase

def a : Key := .sym ⟨7⟩
def b : Key := .sym ⟨3⟩

/-- Symbol keys are visited in insertion order, independent of their IDs. -/
def pair (x y : Value) := plain (((Ordinary.create none).put a
  ⟨.data x true,true,true⟩).put b ⟨.data y true,true,true⟩)

theorem pair_order (x y : Value) : (pair x y).base.ownPropertyKeys = [a,b] := by
  simp [pair,plain,Ordinary.ownPropertyKeys,Ordinary.put,Ordinary.create,a,b,Ordinary.arrayIndex]

theorem own {base : Ordinary} {k : Key} {pr : Property}
    (found : h.objects o = some (plain base)) (atKey : base.own k = some pr) :
    method dispatch o (.own k) h h (.ok (some pr)) := by
  refine ⟨_,.done (base.own k),found,rfl,?_⟩
  rw [atKey]; exact .done

theorem get_data {base : Ordinary} {k : Key} {v : Value} {w e c : Bool}
    (found : h.objects o = some (plain base))
    (atKey : base.own k = some ⟨.data v w,e,c⟩) :
    method dispatch o (.get k (.object o)) h h (.ok v) := by
  rw [← run_invoke]
  exact StandardConstructors.Generic.readOwn (k := k) (w := w) (e := e) (config := c) found rfl rfl atKey

theorem absent_field {v : Value} {k : Key} (found : h.objects o = some (lock (key "value") v))
    (ne : k ≠ key "value") : field dispatch o k h h (.ok none) := by
  refine .inl ⟨h,false,?_,rfl,rfl⟩
  refine ⟨_,ordinaryHas o k,found,rfl,?_⟩
  refine .step (.invoke found (body := .done none) ?_ .done)
    (.step (.invoke found (body := .done none) rfl .done) .done)
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,lock,plain,Ordinary.put,
    Ordinary.create,ne]

def val (v : Value) : Descriptor := ⟨.data (some v) none,none,none⟩

theorem only_value {v : Value} (found : h.objects o = some (lock (key "value") v)) :
    attributes dispatch r (.object o) h h (.ok (val v)) := by
  have miss : ∀ {k}, k ≠ key "value" → field dispatch o k h h (.ok none) := fun {_} => absent_field (initial := initial) (opts := opts) (host := host)
    (policy := policy) found
  have got : field dispatch o (key "value") h h (.ok (some v)) := by
    refine .inl ⟨h,true,?_,.inl ⟨h,v,?_,rfl,rfl⟩⟩
    · refine ⟨_,ordinaryHas o (key "value"),found,rfl,?_⟩
      refine .step (.invoke found (body := .done ((lock (key "value") v).base.own (key "value")))
        rfl .done) ?_
      rw [ReflectAudit.own_locked]
      exact .done
    · exact get_data found (ReflectAudit.own_locked _ _)
  rw [attributes]
  refine .inl ⟨h,none,miss (by decide),.inl ⟨h,none,miss (by decide),.inl ⟨h,_,got,?_⟩⟩⟩
  refine .inl ⟨h,none,miss (by decide),.inl ⟨h,none,?_,.inl ⟨h,none,?_,rfl,rfl⟩⟩⟩
  · exact .inl ⟨h,none,miss (by decide),rfl,rfl⟩
  · exact .inl ⟨h,none,miss (by decide),rfl,rfl⟩

variable {attrs : ObjectId} {x y : Value}

theorem keys (props : h.objects p = some (pair x y)) :
    method dispatch p .ownKeys h h (.ok [a,b]) := by
  refine ⟨_,.done (pair x y).base.ownPropertyKeys,props,rfl,?_⟩
  rw [pair_order]
  exact .done

theorem collecting {ds : Records} {result : Outcome Records}
    (props : h.objects p = some (pair (.object attrs) y))
    (source : h.objects attrs = some (lock (key "value") x))
    (tail : followed (attributes dispatch r y)
      (fun d => success (ds ++ [(a,val x)] ++ [(b,d)])) h h result) :
    collect dispatch r p [a,b] ds h h result := by
  have first : (pair (.object attrs) y).base.own a =
      some ⟨.data (.object attrs) true,true,true⟩ := by
    simp [pair,plain,Ordinary.put,a,b]
  have second : (pair (.object attrs) y).base.own b = some ⟨.data y true,true,true⟩ := by
    simp [pair,plain,Ordinary.put]
  rw [collect]
  refine .inl ⟨h,_,own props first,?_⟩
  refine .inl ⟨h,_,get_data props first,.inl ⟨h,_,only_value source,?_⟩⟩
  refine .inl ⟨h,_,own props second,?_⟩
  exact .inl ⟨h,_,get_data props second,tail⟩

/-- Even a target that is also an alias of an input receives no defines.
Here the inputs contain only data properties, so neither read mutates. -/
theorem conversion_failure (target : ObjectId)
    (props : h.objects p = some (pair (.object attrs) .null))
    (source : h.objects attrs = some (lock (key "value") x)) :
    Runs dispatch h (ObjectFn.defineProperties r (.object target) (.object p))
      h (.error (.fault .typeError)) := by
  change run _ _ _ _ _
  rw [define_objects]
  refine .inl ⟨h,_,keys props,.inr ⟨_,collecting props source ?_,rfl⟩⟩
  exact .inr ⟨.fault .typeError,⟨rfl,rfl⟩,rfl⟩

def original := lock b (.boolean true)
def changed := plain (original.base.put a ⟨.data (.boolean false) false,false,false⟩)

theorem first_write (target : h.objects o = some original) :
    GlobalAudit.define dispatch o a (val (.boolean false)) h (h.set o changed) (.ok ()) := by
  refine .inl ⟨_,true,?_,rfl,rfl⟩
  refine ⟨_,saveChange o original (true,changed.base),target,?_,.step (.write target) .done⟩
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,changed,original,lock,plain,
    Ordinary.defineOwnProperty,Ordinary.put,Descriptor.validate,a,b,Ordinary.create] <;> rfl

theorem second_write (target : h.objects o = some changed) :
    GlobalAudit.define dispatch o b (val (.boolean false)) h h (.error (.fault .typeError)) := by
  refine .inl ⟨h,false,?_,rfl,rfl⟩
  refine ⟨_,.done false,target,?_,.done⟩
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinaryBody,changed,original,lock,plain,
    Ordinary.defineOwnProperty,Ordinary.put,Descriptor.validate,a,b,Ordinary.create] <;> rfl

/-- The same two input keys with two valid descriptors now reach commit.
The first key is created despite a TypeError on the second, locked key. -/
theorem definition_failure (target : h.objects o = some original)
    (props : h.objects p = some (pair (.object attrs) (.object attrs)))
    (source : h.objects attrs = some (lock (key "value") (.boolean false))) :
    Runs dispatch h (ObjectFn.defineProperties r (.object o) (.object p))
      (h.set o changed) (.error (.fault .typeError)) := by
  change run _ _ _ _ _
  rw [define_objects]
  let d := val (.boolean false)
  refine .inl ⟨h,_,keys props,.inl ⟨h,[(a,d),(b,d)],collecting props source ?_,?_⟩⟩
  · exact .inl ⟨h,d,only_value source,rfl,rfl⟩
  · exact .inl ⟨_,(),first_write target,.inr
      ⟨.fault .typeError,second_write (Heap.get_set h o changed),rfl⟩⟩

theorem changed_keys :
    original.base.own a = none ∧
    changed.base.own a = some ⟨.data (.boolean false) false,false,false⟩ ∧
    changed.base.own b = some ⟨.data (.boolean true) false,false,false⟩ := by
  simp [changed,original,lock,plain,Ordinary.put,Ordinary.create,a,b]

end TwoPhase

end Ecma262.Runtime.ObjectDescriptors
