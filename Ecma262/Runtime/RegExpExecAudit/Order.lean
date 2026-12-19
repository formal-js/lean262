module

public import Ecma262.Runtime.RegExpExecAudit.Reentry

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open PromiseAudit (Code entered)
open RegExpMatchAllAudit.Reentry (pop popped shrunk)
open ArrayInstances (lengthProp)
namespace Order
variable {hook : ObjectId}

def source (r : Realm) (hook : ObjectId) (last : Value) : Cell :=
  {base := ((((((Ordinary.create none).put lengthKey (lengthProp 3 true)).put
      (key "0") ⟨.data .null true,true,true⟩).put
      (key "1") ⟨.data (.object hook) true,true,true⟩).put
      (key "2") ⟨.data last true,true,true⟩).put
      (key "exec") ⟨.accessor (some hook) none,true,true⟩).put
      (.sym r.options.toPrimitiveSymbol) ⟨.data (.object hook) true,true,true⟩}

def afterString (r : Realm) (hook : ObjectId) (last : Value) :=
  shrunk (source r hook last) (key "2") 2

def afterLookup (r : Realm) (hook : ObjectId) (last : Value) :=
  shrunk (afterString r hook last) (key "1") 1

def changed (h : Heap) (r : Realm) (obj hook : ObjectId) (last : Value) :=
  popped h obj (source r hook last) (key "2") 2

def touched (h : Heap) (r : Realm) (obj hook : ObjectId) (last : Value) :=
  popped (changed h r obj hook last) obj (afterString r hook last) (key "1") 1

def result (h : Heap) (r : Realm) (obj hook : ObjectId) (last : Value) :=
  popped (touched h r obj hook last) obj (afterLookup r hook last) (key "0") 0

private theorem run_pop {o : Heap} (code : Code r h hook (.array .pop))
    (action : Runs dispatch (entered r hook h) (ArrayFn.pop r (.object obj)) o (.ok v)) :
    Runs dispatch h (call (.object hook) (.object obj) args)
      {o with contexts := h.contexts} (.ok v) := by
  rw [code.call_iff]
  exact withContext_restores _ _ _ _ _ _ (action.expose_normal r)

theorem convert {outString : Outcome JSString} (code : Code r h hook (.array .pop))
    (cell : h.objects obj = some (source r hook v))
    (kind : (∃ s, v = .string s ∧ outString = .ok s) ∨
      (∃ k, v = .symbol k ∧ outString = .error (.fault .typeError))) :
    str dispatch r (.object obj) h (changed h r obj hook v) outString := by
  have obs := pop (initial := initial) (opts := opts) (host := host) (policy := policy)
    (h := entered r hook h) (n := 2) (k := key "2") (v := v) r
    cell rfl rfl rfl (by decide) (by decide +kernel) rfl
  have called : Runs dispatch h (call (.object hook) (.object obj) [.string Hint.string.text])
      (changed h r obj hook v) (.ok v) := run_pop code obs
  change run dispatch _ _ _ _ at called
  obtain ⟨_,live,_,_,yes⟩ := code.live
  rw [run_call,dispatchCall,object_at live,ite_eq_left yes] at called
  have read : readKey dispatch obj (.sym r.options.toPrimitiveSymbol) h h (.ok (.object hook)) := by
    rw [readKey,← run_invoke]
    exact (data_get (k := .sym r.options.toPrimitiveSymbol) (v := .object hook) (w := true)
      (e := true) (kf := true) cell rfl rfl (by simp [source,Ordinary.put]) (RegExpInstances.ecma initial opts host policy)
      _ _).mpr ⟨rfl,rfl⟩
  refine .inl ⟨h,.object hook,read,.inl ⟨h,_,⟨_,live,rfl,rfl⟩,?_⟩⟩
  simp only [yes]
  rcases kind with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> exact .inl ⟨_,_,called,rfl,rfl⟩

private theorem unchanged {i : ObjectId} (ne : i ≠ obj) :
    (changed h r obj hook v).objects i = h.objects i ∧
    (touched h r obj hook v).objects i = h.objects i := by
  simp only [touched,changed,popped,Heap.get_other _ _ _ _ ne,and_self]

theorem overridden (code : Code r h hook (.array .pop))
    (cell : h.objects obj = some (source r hook v)) :
    execute dispatch r obj s (changed h r obj hook v) (result h r obj hook v) (.ok none) := by
  obtain ⟨_,live,tag,owner,yes⟩ := code.live
  have diff : hook ≠ obj := by
    rintro rfl
    cases live.symm.trans cell
    contradiction
  have one : Code r (changed h r obj hook v) hook (.array .pop) :=
    ⟨_,(unchanged diff).1.trans live,tag,owner,yes⟩
  have two : Code r (touched h r obj hook v) hook (.array .pop) :=
    ⟨_,(unchanged diff).2.trans live,tag,owner,yes⟩
  have first : readKey dispatch obj (key "exec") (changed h r obj hook v)
      (touched h r obj hook v) (.ok (.object hook)) :=
    RegExpMatchAllAudit.Reentry.lookup (n := 1) (k := key "1") one
      (Heap.get_set ..) rfl rfl rfl (by decide) (by decide +kernel) rfl rfl
  let mid := touched h r obj hook v
  have raw : Runs dispatch (entered r hook mid) (ArrayFn.pop r (.object obj))
      (popped (entered r hook mid) obj (afterLookup r hook v) (key "0") 0) (.ok .null) :=
    pop (n := 0) (k := key "0") r (Heap.get_set ..) rfl rfl rfl (by decide) (by decide +kernel) rfl
  have callResult : Runs dispatch mid (call (.object hook) (.object obj) [.string s])
      (result h r obj hook v) (.ok .null) := run_pop two raw
  obtain ⟨_,here,_,_,on⟩ := two.live
  refine .inl ⟨touched h r obj hook v,_,first,?_⟩
  simp only [callable_at here,on,ite_true,←run_call]
  exact .inl ⟨_,.null,callResult,rfl,rfl⟩

open Reentry (back restore restorePopped)

/-- Both receiver and argument are the same initially unbranded object.
Array.prototype.pop is used three times, as @@toPrimitive, as the getter
for exec, and finally as the selected override. Swapping conversion and
lookup would make the first returned string a non-callable exec. -/
theorem three_pops (code : Code r h hook (.array .pop))
    (cell : h.objects obj = some (source r hook (.string s)))
    (test : Code r h fn (.regExpMethod .test)) :
    Runs dispatch h (call (.object fn) (.object obj) [.object obj])
      (result h r obj hook (.string s)) (.ok (.boolean false)) := by
  rw [public_iff (op := .test) test]
  let start := entered r fn h
  have inside : Code r start hook (.array .pop) := ⟨code.live⟩
  have seen : start.objects obj = some (source r hook (.string s)) := cell
  refine ⟨result start r obj hook (.string s),(after_ok (op := .test)).mpr
    ⟨_,s,none,convert inside seen (.inl ⟨s,rfl,rfl⟩),overridden inside seen,rfl⟩,?_⟩
  change _ = back (result start r obj hook (.string s)) h.contexts
  simp only [result,touched,changed,restorePopped]
  rfl

/-- Replacing the string by a Symbol aborts immediately after the first
pop. An outer TypeError is allocated *after* the mutation. -/
theorem symbol (code : Code r h hook (.array .pop))
    (cell : h.objects obj = some (source r hook (.symbol sym)))
    (test : Code r h fn (.regExpMethod .test)) (fresh : h.objects id = none) :
    Runs dispatch h (call (.object fn) (.object obj) [.object obj])
      ((changed h r obj hook (.symbol sym)).set id (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  rw [public_iff (op := .test) test]
  let start := entered r fn h
  let mid := changed start r obj hook (.symbol sym)
  let e := errorCell (r.errorProto (.native .typeError))
  have inside : Code r start hook (.array .pop) := ⟨code.live⟩
  have seen : start.objects obj = some (source r hook (.symbol sym)) := cell
  have ne : id ≠ obj := by rintro rfl; rw [cell] at fresh; contradiction
  have free : mid.objects id = none := (unchanged (h := start) ne).1.trans fresh
  refine ⟨mid,mid.set id e,.fault .typeError,(after_error (op := .test)).mpr
    (.inl (convert inside seen (.inr ⟨sym,rfl,rfl⟩))),⟨id,free,rfl,rfl⟩,?_⟩
  change _ = back (mid.set id e) h.contexts
  simp only [mid,restore,changed,restorePopped]
  rfl

end Order
end Ecma262.Runtime.RegExpExecAudit
