module

public import Ecma262.Runtime.RegExpMatchAudit.Public
public import Ecma262.Runtime.ArrayCallbacks.Sparse
public import Ecma262.Runtime.StandardConstructors.Generic.Mutable

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit.Stack
open ReferenceRecords RegExpReplaceAudit WeakConstructors
open StandardConstructors.Generic (readOwn storeLength asReceiver lengthCell sized)
open DestructuringAudit.Fresh (data)
open RegExpInstances (index)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1200000

variable {h : Heap} {r : Realm} {obj pop : ObjectId} {c : Cell}
  {old v : Value} {n : Nat} {k : Key}

abbrev Pop (r : Realm) (h : Heap) (pop : ObjectId) :=
  Entry r h pop (.array .pop) (lit "pop") 0 false

def withIndex (c : Cell) (v : Value) :=
  {c with base := c.base.put (key "lastIndex") (index v true)}

theorem assign_ok (live : h.objects obj = some c) (ordinary : c.flavor = .ordinary)
    (plain : c.typedArray = none) (own : c.base.own (key "lastIndex") = some (index old true))
    (v : Value) (r : Realm) :
    assign (ecmaDispatch r) obj v h (h.set obj (withIndex c v)) (.ok ()) := by
  rw [←run_assign]
  let k := key "lastIndex"
  have route := @RegExpInstances.ecma r {} {} none
  have read : Executes (ecmaDispatch r) h (.invoke obj (.own k)) h (.ok (some (index old true))) := by
    rw [←own]
    exact .invoke live (route _ _ _ _ ordinary plain) .done
  let d : Descriptor := {fields := .data (some v) none}
  have update := route h.contexts obj c (.defineOwn k d) ordinary plain
  change _ = some (saveChange obj c (c.base.defineOwnProperty k d)) at update
  change c.base.own k = _ at own
  rw [Ordinary.defineOwnProperty,own] at update
  have defined : Executes (ecmaDispatch r) h (.invoke obj (.defineOwn k d))
      (h.set obj (withIndex c v)) (.ok true) :=
    .invoke live update (.step (.write live) .done)
  have set := route h.contexts obj c (.set k v (.object obj)) ordinary plain
  exact .step (.invoke live set (.step read (.step read (.step defined .done)))) .done

def deleted (c : Cell) (k : Key) := {c with base := c.base.remove k}
def reduced (c : Cell) (k : Key) (n : Nat) := lengthCell (deleted c k) n
def popped (h : Heap) (obj : ObjectId) (c : Cell) (k : Key) (n : Nat) :=
  (h.set obj (deleted c k)).set obj (reduced c k n)

structure Top (c : Cell) (pop : ObjectId) (n : Nat) (k : Key) (v : Value) : Prop where
  ordinary : c.flavor = .ordinary
  plain : c.typedArray = none
  exec : c.base.own (key "exec") = some (data (.object pop))
  len : c.base.own lengthKey = some (ArrayInstances.lengthProp (n+1) true)
  item : c.base.own k = some (data v)
  small : n+1 < 2^32
  ne : lengthKey ≠ k
  keyAt : ∀ (δ : Dispatch) (h : Heap), Runs δ h (indexKey n) h (.ok k)

theorem Top.call (top : Top c pop n k v) (entry : Pop r h pop) (live : h.objects obj = some c)
    (args : List Value) :
    Runs (ecmaDispatch r) h (Runtime.call (.object pop) (.object obj) args)
      (popped h obj c k n) (.ok v) := by
  apply entry.call_iff.mpr
  let a := enter h r pop
  have here : a.objects obj = some c := live
  have read : Runs (ecmaDispatch r) a (get obj k) a (.ok v) :=
    readOwn here top.ordinary top.plain top.item
  have del : Runs (ecmaDispatch r) a (deletePropertyOrThrow obj k)
      (a.set obj (deleted c k)) (.ok ()) := by
    refine .step (response := .ok true) (.invoke here
      (body := saveChange obj c (true,c.base.remove k)) ?_ (.step (.write here) .done)) .done
    simp [ecmaDispatch,runtimeDispatch,top.ordinary,top.plain,objectDispatch,
      ordinaryBody,Ordinary.delete,top.item,data]
  have len : (deleted c k).base.own lengthKey = some (ArrayInstances.lengthProp (n+1) true) := by
    simp only [deleted,Ordinary.remove,ite_eq_right top.ne,top.len]
  have body : Runs (ecmaDispatch r) a (ArrayFn.pop r (.object obj))
      (popped a obj c k n) (.ok v) := by
    apply Runs.bind_normal (asReceiver here top.ordinary top.plain top.len top.small r)
    apply Runs.bind_normal (top.keyAt _ _)
    apply Runs.bind_normal read
    apply Runs.bind_normal del
    exact Runs.bind_normal (storeLength (Heap.get_set a obj (deleted c k)) top.ordinary top.plain len n) .done
  exact withContext_restores _ h _ _ _ _ (body.expose_normal r)

def response : Value → Effect (Option ObjectId)
  | .null => success none
  | .object result => success (some result)
  | _ => ReferenceRecords.failure .typeError

/-- The dynamic exec is the real Array.prototype.pop function. It
deletes the last numbered property, shortens length, and only then
does RegExpExec check the type of the returned value. -/
theorem Top.execute (top : Top c pop n k v) (entry : Pop r h pop)
    (live : h.objects obj = some c) (s : JSString)
    (result : response v (popped h obj c k n) f out) :
    RegExpReplaceAudit.execute (ecmaDispatch r) r obj s h f out := by
  have read : Runs (ecmaDispatch r) h (get obj (key "exec")) h (.ok (.object pop)) :=
    readOwn live top.ordinary top.plain top.exec
  have call : dispatchCall (ecmaDispatch r) (.object pop) (.object obj) [.string s]
      h (popped h obj c k n) (.ok v) := by
    rw [←run_call]; exact top.call entry live _
  obtain ⟨b,found,_,_,yes,_⟩ := entry.live
  refine .inl ⟨_,_,Conventions.method_iff.mp read,.inl
    ⟨_,true,.inl ⟨_,b,⟨_,found,rfl,rfl⟩,rfl,by rw [yes]⟩,?_⟩⟩
  refine .inl ⟨_,_,call,?_⟩
  cases v <;> exact result

def stack (pop : ObjectId) (flags : JSString) (v : Value) : Cell :=
  let c := sized 2 true
  let a := (c.base.put (key "0") (data .null)).put (key "1") (data v)
  let b := (a.put (key "exec") (data (.object pop))).put (key "flags") (data (.string flags))
  {c with base := b.put (key "lastIndex") (index (.number .negZero) true)}

def fresh (pop : ObjectId) (flags : JSString) (v : Value) :=
  withIndex (stack pop flags v) (.number .zero)
def once (pop : ObjectId) (flags : JSString) (v : Value) :=
  reduced (fresh pop flags v) (key "1") 1

theorem first (pop : ObjectId) (flags : JSString) (v : Value) :
    Top (fresh pop flags v) pop 1 (key "1") v :=
  ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,ArrayCallbacks.Sparse.keyOne⟩

theorem last (pop : ObjectId) (flags : JSString) (v pos : Value) :
    Top (withIndex (once pop flags v) pos) pop 0 (key "0") .null :=
  ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,StandardConstructors.Generic.zeroKey⟩

end Ecma262.Runtime.RegExpMatchAudit.Stack
