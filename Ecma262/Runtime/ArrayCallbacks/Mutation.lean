module

public import Ecma262.Runtime.ArrayCallbacks.Sparse

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

open WeakConstructors (Entry enter)
open Flatten (Installed publicCall)
open StandardConstructors.Generic (sized readOwn asReceiver storeLength frozenLength lengthCell)
open DestructuringAudit.Fresh (data)
open ArrayInstances (lengthProp)
open Sparse (zero one keyOne)

namespace Mutation
variable {w b : Bool}

def pair (w b : Bool) : Cell :=
  let c := sized 2 w
  {c with base := (c.base.put (key "0") (data .null)).put (key "1") (data (.boolean b))}

def deleted (w b : Bool) : Cell :=
  let c := pair w b
  {c with base := (c.base.delete (key "1")).2}

def shrunk (b : Bool) : Cell := lengthCell (deleted true b) 1
def after (h : Heap) (o : ObjectId) (b : Bool) :=
  (h.set o (deleted true b)).set o (shrunk b)

def failed (r : Realm) (h : Heap) (o err : ObjectId) (b : Bool) :=
  (h.set o (deleted false b)).set err (errorCell (r.errorProto (.native .typeError)))

abbrev Pop (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.array .pop) (lit "pop") 0 false

theorem receive (found : h.objects o = some (pair w b)) (r : Realm) :
    Runs (ecmaDispatch r) h (ArrayFn.receiver r (.object o)) h (.ok (o,2)) :=
  asReceiver (w := w) found rfl rfl rfl (by decide) r

theorem getFirst (found : h.objects o = some (pair w b)) (r : Realm) :
    Runs (ecmaDispatch r) h (hasProperty o (key "0")) h (.ok true) ∧
    Runs (ecmaDispatch r) h (get o (key "0")) h (.ok .null) := by
  refine ⟨?_,readOwn (w := true) (e := true) (config := true) found rfl rfl rfl⟩
  refine .step (.invoke found (body := ordinaryHas o (key "0")) rfl ?_) .done
  exact .step (.invoke found (body := .done (some (data .null))) rfl .done) .done

theorem pop_body (found : h.objects o = some (pair w b)) (r : Realm) :
    Runs (ecmaDispatch r) h (ArrayFn.pop r (.object o))
      (if w then after h o b else h.set o (deleted false b))
      (if w then .ok (.boolean b) else .error (.fault .typeError)) := by
  have getLast : Runs (ecmaDispatch r) h (get o (key "1")) h (.ok (.boolean b)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  have remove : Runs (ecmaDispatch r) h (deletePropertyOrThrow o (key "1"))
      (h.set o (deleted w b)) (.ok ()) :=
    .step (response := .ok true) (h' := h.set o (deleted w b)) (.invoke found (body := saveChange o (pair w b)
      ((pair w b).base.delete (key "1"))) rfl (by refine .step (response := .ok ()) (.write found) ?_; exact .done)) .done
  apply Runs.bind_normal (receive found r)
  simp only [show (2 : Nat) ≠ 0 by decide,ite_false,Bind.bind]
  apply Runs.bind_normal (keyOne _ _)
  apply Runs.bind_normal getLast
  apply Runs.bind_normal remove
  cases w
  · exact Runs.bind_abrupt (frozenLength (n := 2) (Heap.get_set h o (deleted false b)) rfl rfl rfl 1)
  · exact Runs.bind_normal (k := fun _ => .done (Value.boolean b))
      (storeLength (n := 2) (Heap.get_set h o (deleted true b)) rfl rfl rfl 1) .done

theorem popped (found : h.objects o = some (pair true b)) (entry : Pop r h fn)
    (args : List Value) : Runs (ecmaDispatch r) h (call (.object fn) (.object o) args)
      (after h o b) (.ok (.boolean b)) := by
  apply entry.call_iff.mpr
  have act := pop_body (h := enter h r fn) found r
  exact withContext_restores _ h _ _ _ _ (act.expose_normal r)

theorem rejected (found : h.objects o = some (pair false b)) (entry : Pop r h fn)
    (space : h.objects err = none) (args : List Value) :
    Runs (ecmaDispatch r) h (call (.object fn) (.object o) args)
      (failed r h o err b) (.error (.thrown (.object err))) := by
  apply entry.call_iff.mpr
  have ne : err ≠ o := by rintro rfl; rw [found] at space; contradiction
  let inner := enter h r fn
  have free := (Heap.get_other inner o err (deleted false b) ne).trans space
  have act := pop_body (h := inner) found r
  exact withContext_restores _ h _ _ _ _ (act.expose_fault r free)

theorem gone (r : Realm) (b : Bool) :
    Runs (ecmaDispatch r) (after h o b) (hasProperty o (key "1")) (after h o b) (.ok false) := by
  have live : (after h o b).objects o = some (shrunk b) := Heap.get_set ..
  refine .step (.invoke live (body := ordinaryHas o (key "1")) rfl ?_) .done
  exact .step (.invoke live (body := .done none) rfl .done)
    (.step (.invoke live (body := .done none) rfl .done) .done)

/-- Both entries are present initially. The callback deletes index 1 while
visiting index 0. Index 1 is still probed because length was snapshotted,
but no second call occurs. -/
theorem forEach_trace (found : h.objects o = some (pair true b)) (entry : Pop r h fn) :
    Prefix (ecmaDispatch r) ⟨r,o,.object fn,.object o,.each⟩ 0 0 h
      [.hit (key "0") .null (.boolean b),.hole (key "1")] (after h o b) := by
  have read := getFirst found r
  refine .cons (hit.mpr ⟨zero,_,_,read.1,read.2,popped found entry _⟩)
    ⟨rfl,rfl⟩ rfl (.cons (hole.mpr ⟨one,gone r b⟩) ⟨rfl,rfl⟩ rfl .nil)

theorem forEach (ins : Installed r h) (found : h.objects o = some (pair true b)) (entry : Pop r h fn) :
    Runs (ecmaDispatch r) h (publicCall r (lit "forEach") (.object o) [.object fn,.object o])
      (after h o b) (.ok .undefined) := by
  refine ok (op := .forEach) ins (fun active => ?_) rfl
  let inside := enter h r active
  have called : Pop r inside fn := entry.after rfl
  refine start (receive (h := inside) found r) (callback called)
    (startHeap := inside) (mode := .each) ⟨rfl,rfl⟩ ?_
  exact scan_ok.mpr (.inl ⟨_,rfl,forEach_trace (h := inside) found called,rfl⟩)

def quant (all : Bool) : Method := if all then .every else .some

/-- A separate two-element source makes a second callback possible. The
first callback pops the decisive Boolean from the other receiver. Both
quantifiers stop there, leaving its first element undisturbed. -/
theorem short (ins : Installed r h) (all : Bool) (found : h.objects o = some (pair false true))
    (arg : h.objects t = some (pair true (!all))) (entry : Pop r h fn) :
    Runs (ecmaDispatch r) h (publicCall r (quant all).label (.object o) [.object fn,.object t])
      (after h t (!all)) (.ok (.boolean (!all))) := by
  refine ok ins (fun active => ?_) rfl
  let inside := enter h r active
  have called : Pop r inside fn := entry.after rfl
  refine start (receive (h := inside) found r) (callback called)
    (startHeap := inside) (mode := .test all) ?_ ?_
  · cases all <;> exact ⟨rfl,rfl⟩
  have read := getFirst (h := inside) found r
  apply scan_ok.mpr
  refine .inr ⟨[],_,key "0",.null,.boolean (!all),!all,by decide,.nil,?_,?_,rfl,rfl⟩
  · cases all <;> rfl
  · exact hit.mpr ⟨zero,_,_,read.1,read.2,popped (h := inside) arg called _⟩

/-- A failed length write happens after deletion. The inner pop allocates
one TypeError. The outer forEach propagates that same object and the
already modified receiver without creating a second exception. -/
theorem abrupt (ins : Installed r h) (found : h.objects o = some (pair false b))
    (entry : Pop r h fn) (space : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r (lit "forEach") (.object o) [.object fn,.object o])
      (failed r h o err b) (.error (.thrown (.object err))) := by
  obtain ⟨active,link⟩ := ArrayPublic.entry ins (listed .forEach)
  let inside := enter h r active
  let last := failed r inside o err b
  have called : Pop r inside fn := entry.after rfl
  refine (observed_iff (op := .forEach) ins link).mpr ⟨last,last,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
  refine start (receive (h := inside) found r) (callback called)
    (startHeap := inside) (mode := .each) ⟨rfl,rfl⟩ ?_
  have read := getFirst (h := inside) found r
  exact scan_error.mpr ⟨[],inside,by decide,.nil,.inl (probe_error.mpr
    ⟨_,zero,.inr ⟨_,read.1,.inr ⟨_,_,read.2,rejected (h := inside) found called space _⟩⟩⟩)⟩

end Mutation
end Ecma262.Runtime.ArrayCallbacks
