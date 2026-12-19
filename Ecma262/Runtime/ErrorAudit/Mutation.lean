module

public import Ecma262.Runtime.ErrorAudit.Display
public import Ecma262.Runtime.ArrayFolds.Mutation

@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Mutation
open StandardConstructors.Generic
open ArrayInstances (lengthProp)
open ArrayFolds.Sparse (Pop)
variable {owner : Realm} {cb : ObjectId} {i : Nat} {idx field : Key}

def dropLast (c : Cell) (idx : Key) := {c with base := c.base.remove idx}

def changed (c : Cell) (idx : Key) (i : Nat) := lengthCell (dropLast c idx) i

def updates (h : Heap) (o : ObjectId) (c : Cell) (idx : Key) (i : Nat) :=
  (h.set o (dropLast c idx)).set o (changed c idx i)

structure Top (c : Cell) (idx : Key) (i : Nat) (v : Value) : Prop where
  kind : c.flavor = .ordinary
  plain : c.typedArray = none
  size : c.base.own lengthKey = some (lengthProp (i+1) true)
  small : i+1 < 2^32
  index : Ordinary.arrayIndex idx = some i
  value : c.base.own idx = some ⟨.data v true,true,true⟩
  later : (dropLast c idx).base.own lengthKey = some (lengthProp (i+1) true)

theorem pop (found : h.objects o = some c) (info : Top c idx i v) :
    Runs dispatch h (ArrayFn.pop r (.object o)) (updates h o c idx i) (.ok v) := by
  have remove : Runs dispatch h (deletePropertyOrThrow o idx)
      (h.set o (dropLast c idx)) (.ok ()) := by
    refine .step (response := .ok true) (.invoke found
      (body := saveChange o c (true,(dropLast c idx).base)) ?_
        (.step (.write found) .done)) .done
    rw [RegExpInstances.ecma _ _ _ _ _ _ _ _ info.kind info.plain]
    simp only [ordinaryBody,Ordinary.delete,info.value]
    rfl
  obtain ⟨k,eq,fmt⟩ := TemplateAudit.key_at dispatch h (i := i)
    (by have := info.small; omega)
  have same := ArrayInstances.index_unique eq info.index
  subst k
  apply Runs.bind_normal (asReceiver found info.kind info.plain info.size info.small r)
  apply Runs.bind_normal fmt.run
  apply Runs.bind_normal (readOwn found info.kind info.plain info.value)
  apply Runs.bind_normal remove
  exact Runs.bind_normal (storeLength (Heap.get_set h o (dropLast c idx))
    info.kind info.plain info.later i) .done

def returned (owner : Realm) (h : Heap) (o cb : ObjectId) (c : Cell) (idx : Key) (i : Nat) :=
  {updates (enter h owner cb) o c idx i with contexts := h.contexts}

theorem other {q : ObjectId} (diff : q ≠ o) :
    (returned owner h o cb c idx i).objects q = h.objects q := by
  dsimp only [returned,updates]
  rw [Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ diff]
  rfl

theorem getter (found : h.objects o = some c) (live : Pop owner h cb)
    (info : Top c idx i v)
    (access : c.base.own field = some ⟨.accessor (some cb) none,true,true⟩) :
    method dispatch o (.get field (.object o)) h (returned owner h o cb c idx i) (.ok v) := by
  have ordinary : RegExpInstances.OrdinaryMethods dispatch := RegExpInstances.ecma initial opts host policy
  refine ⟨_,ordinaryGet o field (.object o),found,ordinary _ _ _ _ info.kind info.plain,?_⟩
  have own : Runs dispatch h (invoke o (.own field)) h
      (.ok (some ⟨.accessor (some cb) none,true,true⟩)) := by
    rw [StringInstances.invoke_iff (p := .done _) found (ordinary _ _ _ _ info.kind info.plain)]
    change Runs _ _ (.done (c.base.own field)) _ _
    rw [access]; exact .done
  apply Runs.bind_normal own
  change Runs dispatch h (call (.object cb) (.object o) []) _ _
  rw [live.call_iff,WeakConstructors.wrap,GlobalAudit.restored]
  exact ⟨_,BufferConstructors.exposed_ok.mpr (pop (h := enter h owner cb) found info),rfl⟩

def receiver (cb : ObjectId) (n m : JSString) : Cell :=
  {base := (((((Ordinary.create none).put lengthKey (lengthProp 2 true)).put
    (key "0") ⟨.data (.string m) true,true,true⟩).put
    (key "1") ⟨.data (.string n) true,true,true⟩).put
    (key "name") ⟨.accessor (some cb) none,true,true⟩).put
    (key "message") ⟨.accessor (some cb) none,true,true⟩}

def remaining (cb : ObjectId) (n m : JSString) := changed (receiver cb n m) (key "1") 1

def spent (cb : ObjectId) (n m : JSString) := changed (remaining cb n m) (key "0") 0

/-- Both properties are accessors, with Array.prototype.pop as the getter.
Calling the second with the original heap would observe the wrong value.
The result holds also if the getters come from a different realm. -/
theorem display (ins : Installed r h) (live : Pop owner h cb) {n m s : JSString}
    (found : h.objects o = some (receiver cb n m)) (text : s.val = format n m) :
    ∃ z, Runs dispatch h (publicCall r .display (.object o) args) z (.ok (.string s)) ∧
      z.objects o = some (spent cb n m) ∧ z.contexts = h.contexts ∧
      (spent cb n m).base.own lengthKey = some (lengthProp 0 true) ∧
      (spent cb n m).base.own (key "1") = none ∧
      (spent cb n m).base.own (key "0") = none := by
  obtain ⟨fn,link⟩ := ins.methods .display
  have ne : cb ≠ o := by
    obtain ⟨_,seen,_,_,callable,_⟩ := live.live
    rintro rfl
    rw [found] at seen; cases seen; cases callable
  let start := enter h r fn
  let next := returned owner start o cb (receiver cb n m) (key "1") 1
  let last := returned owner next o cb (remaining cb n m) (key "0") 0
  have one : Top (receiver cb n m) (key "1") 1 (.string n) :=
    ⟨rfl,rfl,rfl,by decide,by decide +kernel,rfl,rfl⟩
  have zero : Top (remaining cb n m) (key "0") 0 (.string m) :=
    ⟨rfl,rfl,rfl,by decide,by decide +kernel,rfl,rfl⟩
  have first : property dispatch r o (key "name") (lit "Error") start next (.ok n) :=
    .inl ⟨_,_,getter (h := start) found (live.after rfl) one rfl,rfl,rfl⟩
  have seen : next.objects o = some (remaining cb n m) := Heap.get_set ..
  have second : property dispatch r o (key "message") JSString.empty next last (.ok m) :=
    .inl ⟨_,_,getter seen (live.after (other ne)) zero rfl,rfl,rfl⟩
  refine ⟨{last with contexts := h.contexts},?_,Heap.get_set ..,rfl,rfl,rfl,rfl⟩
  exact (display_ok ins link).mpr ⟨_,_,_,_,s,first,second,text,rfl,rfl⟩

end Mutation
end Ecma262.Runtime.ErrorAudit
