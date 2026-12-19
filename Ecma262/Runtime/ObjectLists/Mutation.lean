module

public import Ecma262.Runtime.ObjectLists.Plain
public import Ecma262.Runtime.ArrayFolds.Mutation

@[expose] public section

namespace Ecma262.Runtime.ObjectLists.Mutation
open ReferenceRecords WeakConstructors StandardConstructors.Generic
open ArrayFolds.Sparse (Pop)
open ArrayInstances (lengthProp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

/-- Array-like receiver created in the order length, 1, 0. Its first
enumerated string property is an accessor whose actual getter is the
built-in Array.prototype.pop. It deletes the next key in the snapshot. -/
def receiver (getter : ObjectId) (v : Value) : Cell :=
  {base := (((Ordinary.create none).put lengthKey (lengthProp 2 true)).put
    (key "1") ⟨.data v true,true,true⟩).put (key "0") ⟨.accessor (some getter) none,true,true⟩}

def deleted (getter : ObjectId) (v : Value) : Cell :=
  let c := receiver getter v
  {c with base := c.base.remove (key "1")}

def changed (getter : ObjectId) (v : Value) : Cell := lengthCell (deleted getter v) 1

variable {r initial : Realm} {h : Heap} {o cb : ObjectId} {v : Value}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem order (cb : ObjectId) (v : Value) :
    (receiver cb v).base.ownPropertyKeys = [key "0",key "1",lengthKey] := by
  have ord : (receiver cb v).base.order = [lengthKey,key "1",key "0"] := rfl
  rw [Ordinary.ownPropertyKeys,ord]
  have one : Ordinary.arrayIndex (key "1") = some 1 := by decide +kernel
  have zero : Ordinary.arrayIndex (key "0") = some 0 := by decide +kernel
  have len : Ordinary.arrayIndex lengthKey = none := by decide +kernel
  simp only [List.filterMap_cons,List.filterMap_nil,len,one,zero,Option.map_some,Option.map_none]
  simp
  decide +kernel

def updates (h : Heap) (o cb : ObjectId) (v : Value) :=
  (h.set o (deleted cb v)).set o (changed cb v)

theorem pop (found : h.objects o = some (receiver cb v)) :
    Runs dispatch h (ArrayFn.pop r (.object o)) (updates h o cb v) (.ok v) := by
  have length : (receiver cb v).base.own lengthKey = some (lengthProp 2 true) := rfl
  have one : (receiver cb v).base.own (key "1") = some ⟨.data v true,true,true⟩ := rfl
  have remove : Runs dispatch h (deletePropertyOrThrow o (key "1"))
      (h.set o (deleted cb v)) (.ok ()) := by
    refine .step (response := .ok true) (.invoke found
      (body := saveChange o (receiver cb v) (true,(deleted cb v).base)) ?_
        (.step (.write found) .done)) .done
    change some (saveChange o (receiver cb v) ((receiver cb v).base.delete (key "1"))) = _
    rw [Ordinary.delete,one]
    rfl
  have later : (deleted cb v).base.own lengthKey = some (lengthProp 2 true) := rfl
  obtain ⟨k,idx,fmt⟩ := TemplateAudit.key_at dispatch h (i := 1) (by decide)
  have eq : k = key "1" := ArrayInstances.index_unique idx (by decide +kernel)
  subst k
  apply Runs.bind_normal (asReceiver found rfl rfl length (by decide) r)
  apply Runs.bind_normal fmt.run
  apply Runs.bind_normal (readOwn found rfl rfl one)
  apply Runs.bind_normal remove
  exact Runs.bind_normal (storeLength (Heap.get_set h o (deleted cb v)) rfl rfl later 1) .done

def returned (r : Realm) (h : Heap) (o cb : ObjectId) (v : Value) :=
  {updates (enter h r cb) o cb v with contexts := h.contexts}

theorem getter (found : h.objects o = some (receiver cb v)) (live : Pop r h cb) :
    method dispatch o (.get (key "0") (.object o)) h (returned r h o cb v) (.ok v) := by
  refine ⟨_,ordinaryGet o (key "0") (.object o),found,rfl,?_⟩
  have own : Runs dispatch h (invoke o (.own (key "0"))) h
      (.ok (some ⟨.accessor (some cb) none,true,true⟩)) :=
    .step (.invoke found (body := .done _) rfl .done) .done
  apply Runs.bind_normal own
  change Runs dispatch h (call (.object cb) (.object o) []) _ _
  rw [live.call_iff,wrap,GlobalAudit.restored]
  exact ⟨_,BufferConstructors.exposed_ok.mpr (pop (h := enter h r cb) found),rfl⟩

theorem keys (found : h.objects o = some (receiver cb v)) :
    entries dispatch r o .key h = success [.string (lit "0"),.string (lit "1")] h := by
  rw [plain_keys found ⟨rfl,rfl⟩,order]
  rfl

theorem values (found : h.objects o = some (receiver cb v)) (live : Pop r h cb) :
    entries dispatch r o .value h (returned r h o cb v) (.ok [v]) := by
  have plain : Enumeration.Immediate.Plain (receiver cb v) := ⟨rfl,rfl⟩
  have now : (returned r h o cb v).objects o = some (changed cb v) := Heap.get_set ..
  rw [entries,resume (snapshot found plain),order,walk]
  refine followed_ok.mpr ⟨returned r h o cb v,[v],?_,?_⟩
  · exact followed_ok.mpr ⟨h,_,⟨_,_,found,rfl,.done⟩,
      followed_ok.mpr ⟨_,_,getter found live,rfl,rfl⟩⟩
  · rw [walk]
    refine followed_ok.mpr ⟨returned r h o cb v,[v],?_,?_⟩
    · exact followed_ok.mpr ⟨_,_,⟨_,_,now,rfl,.done⟩,rfl,rfl⟩
    rw [walk]
    exact followed_ok.mpr ⟨_,[v],followed_ok.mpr ⟨_,_,⟨_,_,now,rfl,.done⟩,rfl,rfl⟩,rfl,rfl⟩

end Ecma262.Runtime.ObjectLists.Mutation
