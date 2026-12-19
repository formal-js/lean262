module

public import Ecma262.Runtime.StringIterators.Install
public import Ecma262.Runtime.StringIterators.Walk

@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ContainerIterators
open StandardConstructors.Generic (pushed)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {h f : Heap} {g fn ctor id box : ObjectId} {c : Cell} {s : JSString} {state : GeneratorState}
  {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def boxed (r : Realm) (s : JSString) (h : Heap) (box : ObjectId) :=
  h.set box (StringInstances.initial s (some r.stringProto))

theorem InstalledPair.keep (p : InstalledPair r h c ctor fn) (free : h.objects id = none)
    (updated : Cell) : InstalledPair r (h.set id updated) c ctor fn := by
  have stay {z old} (live : h.objects z = some old) : (h.set id updated).objects z = some old :=
    (h.get_other _ _ _ (decidedFresh free live)).trans live
  exact ⟨stay p.instanceProto,stay p.iterProto,stay p.factory,stay p.next⟩

/-- GetMethod looks through the temporary String exotic object. Its
virtual code-unit keys cannot mask the inherited symbol property. -/
theorem getFactory (p : InstalledPair r h c ctor fn)
    (flavor : c.flavor = .string JSString.empty) (plain : c.typedArray = none)
    (s : JSString) (free : h.objects box = none) :
    Runs (ecmaDispatch caller opts host policy) h (getMethod r (.string s) (.sym r.iteratorSymbol))
      (boxed r s h box) (.ok (some ctor)) := by
  let δ := ecmaDispatch caller opts host policy
  let value := StringInstances.initial s (some r.stringProto)
  let mid := boxed r s h box
  have pair : InstalledPair r mid c ctor fn := p.keep free value
  have live : mid.objects box = some value := h.get_set _ _
  have dispatch : StringInstances.UsesString δ mid r.stringProto (linked r c ctor) JSString.empty
      ((mid.contexts.head?.map ExecutionContext.realm).getD caller) := by
    intro α m
    simp only [linked,RealmStages.data,δ,ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch]
    rfl
  have found : StringInstances.own JSString.empty (linked r c ctor) (.sym r.iteratorSymbol) =
      some ⟨.data (.object ctor) true,false,true⟩ := by
    simp [StringInstances.own,linked,RealmStages.data,Ordinary.put]
  have lookup : Runs δ h (getV r (.string s) (.sym r.iteratorSymbol)) mid (.ok (.object ctor)) := by
    unfold getV
    apply Runs.bind_normal (StringInstances.boxed δ r s free)
    have own := StringInstances.own_data_get pair.instanceProto dispatch found (.string s)
    have parent := StringInstances.inherited_get (k := .sym r.iteratorSymbol) live
      (StringInstances.ecma_string caller opts host policy mid box (StringInstances.shape_initial s _))
      (by simp [StringInstances.own,StringInstances.virtualOwn,StringInstances.locate,value,
        StringInstances.initial,Ordinary.put,Ordinary.create,lengthKey,Invariants.unitName]) (proto := r.stringProto) rfl (.string s)
    exact (parent _ _).mpr ((own _ _).mpr ⟨rfl,rfl⟩)
  unfold getMethod
  apply Runs.bind_normal lookup
  exact .step (.read pair.factory) .done

theorem getNext (live : h.objects g = some (cell r state))
    (proto : h.objects r.stringIteratorProto = some (tagged r fn)) :
    Runs (ecmaDispatch caller opts host policy) h (get g (key "next")) h (.ok (.object fn)) := by
  refine .step (.invoke live (body := ordinaryGet g (key "next") (.object g)) rfl ?_) .done
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  refine .step (.invoke live (body := .done (some r.stringIteratorProto)) rfl .done) ?_
  refine .step (.invoke proto (body := ordinaryGet r.stringIteratorProto (key "next") (.object g))
    rfl ?_) .done
  exact .step (.invoke proto (body := .done (some ⟨.data (.object fn) true,false,true⟩)) rfl .done) .done

theorem acquire (p : InstalledPair r h c ctor fn)
    (flavor : c.flavor = .string JSString.empty) (plain : c.typedArray = none)
    (s : JSString) (room : h.objects box = none) (free : h.objects g = none)
    (sep : g ≠ box) (clean : h.generators g = none) :
    let f := created r s (boxed r s h box) g
    Runs (ecmaDispatch caller opts host policy) h (getSyncIterator r (.string s))
      f (.ok ⟨g,.object fn,false⟩) ∧ Active r s f g 0 ∧ InstalledPair r f c ctor fn := by
  intro final
  let mid := boxed r s h box
  have prior : InstalledPair r mid c ctor fn := p.keep room _
  have fresh : mid.objects g = none := (h.get_other _ _ _ sep).trans free
  have last : InstalledPair r final c ctor fn := by
    obtain ⟨a,b,x,y⟩ := prior.keep fresh (cell r .suspendedStart)
    exact ⟨a,b,x,y⟩
  obtain ⟨run,active⟩ := create (caller := caller) (opts := opts) (host := host)
    (policy := policy) prior.methods.1 s fresh clean []
  refine ⟨?_,active,last⟩
  unfold getSyncIterator
  apply Runs.bind_normal (getFactory p flavor plain s room)
  change Runs _ _ (getIteratorFromMethod (.string s) ctor) _ _
  unfold getIteratorFromMethod
  apply Runs.bind_normal run
  change Runs _ _ (getIteratorDirect g) _ _
  unfold getIteratorDirect
  apply Runs.bind_normal (getNext active.live last.iterProto)
  exact .done

theorem prototype_not_iterator (p : InstalledPair r h c ctor fn)
    (free : h.objects id = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) (.object r.stringIteratorProto) args)
      (raised r h id) (.error (.thrown (.object id))) := by
  apply mismatch p.methods.2 free
  have seen : (pushed r h fn).objects r.stringIteratorProto = some (tagged r fn) := p.iterProto
  exact .step (.read seen) .done

theorem wrong_brand {actual : Mode α} (method : Installed h fn r .stringNext)
    (live : h.objects g = some (actual.cell owner state)) (free : h.objects id = none)
    (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      (raised r h id) (.error (.thrown (.object id))) := by
  apply mismatch method free
  have seen : (pushed r h fn).objects g = some (actual.cell owner state) := live
  refine .step (.read seen) ?_
  have different : actual.tag ≠ .string := by cases actual <;> intro h <;> cases h
  simp [Program.bind,Mode.cell,ClosureIterators.brand_eq,different]
  exact .done

end Ecma262.Runtime.StringIterators
