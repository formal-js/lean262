module

public import Ecma262.Runtime.PromiseAudit.Resolution
public import Ecma262.Runtime.PromiseAudit.Frame

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {h f : Heap} {o : ObjectId} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}

/-- Use the real final-heap getter identity. This argument does not depend
on any addresses chosen by the installation witness. -/
theorem Record.species_get (live : Record r h) (recv : Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (invoke r.promiseConstructor (.get (.sym r.speciesSymbol) recv)) h (.ok recv) := by
  let k := Key.sym r.speciesSymbol
  let δ := ecmaDispatch caller opts host policy
  obtain ⟨getter,desc,entry⟩ := live.species
  obtain ⟨c,found,flavor,_⟩ := live.constructorAt.live
  simp only [own,found,Option.bind_some] at desc
  have ownRun : Runs δ h (invoke r.promiseConstructor (.own k)) h
      (.ok (some ⟨.accessor (some getter) none,false,true⟩)) := by
    rw [←desc]
    refine .step (.invoke found (body := .done (c.base.own k)) ?_ .done) .done
    simp [δ,ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  refine .step (.invoke found (body := ordinaryGet r.promiseConstructor k recv) ?_ ?_) .done
  · simp [k,ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  · unfold ordinaryGet
    exact Runs.bind_normal ownRun (entry.code.species recv [])

theorem Record.inherit (live : Record r h) (cell : h.objects o = some (initial r.promiseProto))
    {k : Key} {v : Value} {w e b : Bool}
    (desc : own h r.promiseProto k = some ⟨.data v w,e,b⟩) :
    Runs (ecmaDispatch caller opts host policy) h (get o k) h (.ok v) := by
  let δ := ecmaDispatch caller opts host policy
  obtain ⟨c,found,flavor,typed,_⟩ := live.ordinary
  simp only [own,found,Option.bind_some] at desc
  have ownRun : Runs δ h (invoke r.promiseProto (.own k)) h (.ok (some ⟨.data v w,e,b⟩)) := by
    rw [←desc]
    exact .step (.invoke found (body := .done (c.base.own k))
      (RegExpInstances.ecma _ _ _ _ _ _ _ _ flavor typed) .done) .done
  refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
  refine .step (.invoke found (body := ordinaryGet r.promiseProto k (.object o))
    (RegExpInstances.ecma _ _ _ _ _ _ _ _ flavor typed) ?_) .done
  unfold ordinaryGet
  exact Runs.bind_normal ownRun .done

theorem Record.default_species (live : Record r h) (cell : h.objects o = some (initial r.promiseProto))
    (defaultCtor : ObjectId) :
    Runs (ecmaDispatch caller opts host policy) h (speciesConstructor r o defaultCtor) h
      (.ok r.promiseConstructor) := by
  obtain ⟨c,found,_,_,_,make⟩ := live.constructorAt.live
  exact selected (live.inherit cell live.backward) (live.species_get _) ⟨c,found,make⟩

/-- The builtin methods reached by ordinary inheritance are exactly the
implementations that use the species, capability and brand rules. -/
theorem Record.inherited_method (live : Record r h) (cell : h.objects o = some (initial r.promiseProto))
    {name : JSString} {n : Nat} {op : PromiseMethod} (row : (name,n,Tag.method op) ∈ methods)
    (args : List Value) :
    ∃ fn, Runs (ecmaDispatch caller opts host policy) h (get o (.str name)) h (.ok (.object fn)) ∧
      ∀ final out,
        Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args) final out ↔
        Runs (ecmaDispatch caller opts host policy) h
          (active r fn (promiseMethod r op (.object o) args)) final out := by
  obtain ⟨fn,link,entry⟩ := live.methodsAt _ row
  exact ⟨fn,live.inherit cell link,fun _ _ => entry.code.call_iff _ _⟩

theorem Record.static_method (live : Record r h) {name : JSString} {n : Nat} {op : Tag}
    (row : (name,n,op) ∈ statics) (recv : Value) (args : List Value) :
    ∃ fn, own h r.promiseConstructor (.str name) = some (Attributes.data {} (.object fn)) ∧
      ∀ final out,
        Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) final out ↔
        Runs (ecmaDispatch caller opts host policy) h
          (active r fn (builtinCall r fn op.code recv args opts)) final out := by
  obtain ⟨fn,link,entry⟩ := live.staticsAt _ row
  exact ⟨fn,link,fun _ _ => entry.code.call_iff _ _⟩

def put (c : Cell) (k : Key) (o : ObjectId) : Cell :=
  {c with base := c.base.put k ⟨.data (.object o) true,true,true⟩}

def fields (r : Realm) (cap : PromiseCapability) : Cell :=
  put (put (put {base := Ordinary.create (some r.objectProto)} (key "promise") cap.promise)
    (key "resolve") cap.resolve) (key "reject") cap.reject

theorem resolvers (free : h.objects o = none) (r : Realm) (cap : PromiseCapability) :
    ∃ final, Runs (ecmaDispatch caller opts host policy) h
      (PromiseFn.resolversObject r cap) final (.ok (.object o)) ∧
    final.objects o = some (fields r cap) ∧
    (fields r cap).base.order = [key "promise",key "resolve",key "reject"] ∧
    own final o (key "promise") = some ⟨.data (.object cap.promise) true,true,true⟩ ∧
    own final o (key "resolve") = some ⟨.data (.object cap.resolve) true,true,true⟩ ∧
    own final o (key "reject") = some ⟨.data (.object cap.reject) true,true,true⟩ := by
  let c : Cell := {base := Ordinary.create (some r.objectProto)}
  let a := put c (key "promise") cap.promise
  let b := put a (key "resolve") cap.resolve
  let first := h.set o c
  let second := first.set o a
  let third := second.set o b
  let last := third.set o (fields r cap)
  have one : first.objects o = some c := Heap.get_set _ _ _
  have two : second.objects o = some a := Heap.get_set _ _ _
  have three : third.objects o = some b := Heap.get_set _ _ _
  have four : last.objects o = some (fields r cap) := Heap.get_set _ _ _
  refine ⟨last,?_,four,rfl,?_,?_,?_⟩
  · refine .step (.alloc free) ?_
    refine .step (.invoke one (body := saveChange o c (true,a.base)) rfl (.step (.write one) .done)) ?_
    refine .step (.invoke two (body := saveChange o a (true,b.base)) rfl (.step (.write two) .done)) ?_
    exact .step (.invoke three (body := saveChange o b (true,(fields r cap).base)) rfl
      (.step (.write three) .done)) .done
  all_goals rw [own,four]; rfl

end Ecma262.Runtime.PromiseAudit
