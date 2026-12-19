module

public import Ecma262.Runtime.RegExpMatchAllAudit.Iteration
public import Ecma262.Runtime.StandardConstructors.Generic.Receivers

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit.Reentry
open ReferenceRecords PromiseAudit StandardConstructors.Generic RegExpReplaceAudit
open ArrayInstances (lengthProp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

/-- A species matcher with a stateful getter for "exec". Its getter is
Array.prototype.pop, working on the matcher itself as an array-like object.
The first lookup yields a bound next method, the second a constant function. -/
def matcher (getter bound constant : ObjectId) : Cell :=
  {base := ((((Ordinary.create none).put lengthKey (lengthProp 2 true)).put
    (key "0") ⟨.data (.object constant) true,true,true⟩).put
    (key "1") ⟨.data (.object bound) true,true,true⟩).put
    (key "exec") ⟨.accessor (some getter) none,true,true⟩}

def deleted (c : Cell) (k : Key) := {c with base := c.base.remove k}

def shrunk (c : Cell) (k : Key) (n : Nat) := lengthCell (deleted c k) n

def popped (h : Heap) (o : ObjectId) (c : Cell) (k : Key) (n : Nat) :=
  (h.set o (deleted c k)).set o (shrunk c k n)

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h : Heap} {obj getter bound constant : ObjectId} {c : Cell}
    {k : Key} {n : Nat} {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem pop (r : Realm) (found : h.objects obj = some c) (tag : c.flavor = .ordinary)
    (plain : c.typedArray = none) (len : c.base.own lengthKey = some (lengthProp (n+1) true))
    (small : n+1 < 2^32) (idx : Ordinary.arrayIndex k = some n)
    (item : c.base.own k = some ⟨.data v true,true,true⟩) :
    Runs dispatch h (ArrayFn.pop r (.object obj)) (popped h obj c k n) (.ok v) := by
  have remove : Runs dispatch h (deletePropertyOrThrow obj k) (h.set obj (deleted c k)) (.ok ()) := by
    refine .step (response := .ok true) (.invoke found
      (body := saveChange obj c (true,(deleted c k).base)) ?_
      (.step (.write found) .done)) .done
    simp only [ecmaDispatch,runtimeDispatch,tag,objectDispatch,plain,ordinaryBody,Ordinary.delete,
      item,deleted]
    rfl
  have ne : lengthKey ≠ k := (ArrayInstances.not_length idx).symm
  have later : (deleted c k).base.own lengthKey = some (lengthProp (n+1) true) := by
    simp [deleted,Ordinary.remove,ne,len]
  obtain ⟨j,number,fmt⟩ := TemplateAudit.key_at dispatch h (i := n) (by omega)
  cases ArrayInstances.index_unique number idx
  apply Runs.bind_normal (asReceiver found tag plain len small r)
  apply Runs.bind_normal fmt.run
  apply Runs.bind_normal (readOwn found tag plain item)
  apply Runs.bind_normal remove
  exact Runs.bind_normal (storeLength (Heap.get_set h obj (deleted c k)) tag plain later n) .done

theorem lookup (code : Code r h getter (.array .pop))
    (found : h.objects obj = some c) (tag : c.flavor = .ordinary)
    (plain : c.typedArray = none) (len : c.base.own lengthKey = some (lengthProp (n+1) true))
    (small : n+1 < 2^32) (idx : Ordinary.arrayIndex k = some n)
    (item : c.base.own k = some ⟨.data v true,true,true⟩)
    (access : c.base.own (key "exec") = some ⟨.accessor (some getter) none,true,true⟩) :
    readKey dispatch obj (key "exec") h (popped h obj c k n) (.ok v) := by
  refine ⟨_,ordinaryGet obj (key "exec") (.object obj),found,?_,?_⟩
  · simp [ecmaDispatch,runtimeDispatch,tag,objectDispatch,plain,ordinaryBody]
  have own : Runs dispatch h (invoke obj (.own (key "exec"))) h
      (.ok (some ⟨.accessor (some getter) none,true,true⟩)) := by
    refine .step (.invoke found (body := .done _) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,objectDispatch,plain,ordinaryBody,access]
  apply Runs.bind_normal own
  change Runs dispatch h (call (.object getter) (.object obj) []) _ _
  rw [code.call_iff,active,GlobalAudit.restored]
  exact ⟨_,BufferConstructors.exposed_ok.mpr (pop (h := entered r getter h) r found tag plain len
    small idx item),rfl⟩

def reduced (getter bound constant : ObjectId) :=
  shrunk (matcher getter bound constant) (key "1") 1

theorem first (code : Code r h getter (.array .pop))
    (found : h.objects obj = some (matcher getter bound constant)) :
    readKey dispatch obj (key "exec") h
      (popped h obj (matcher getter bound constant) (key "1") 1) (.ok (.object bound)) :=
  lookup code found rfl rfl rfl (by decide) (by decide +kernel) rfl rfl

theorem second (code : Code r h getter (.array .pop))
    (found : h.objects obj = some (reduced getter bound constant)) :
    readKey dispatch obj (key "exec") h
      (popped h obj (reduced getter bound constant) (key "0") 0) (.ok (.object constant)) :=
  lookup code found rfl rfl rfl (by decide) (by decide +kernel) rfl rfl

end Ecma262.Runtime.RegExpMatchAllAudit.Reentry
